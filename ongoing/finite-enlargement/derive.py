"""Discover a list of seven square words and identities for the others.

Run with no arguments to compare regenerated programs. Pass --out DIRECTORY
to write copies separately. Search uses the supplied cube implementation.
The matrix verifier verify_seven.py uses a different representation.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from itertools import combinations
from pathlib import Path
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PACKET = HERE.parents[1] / "contributions" / "finite-enlargement"


def cancel(word):
    acc = []
    for i in word:
        if acc and acc[-1] == -i:
            acc.pop()
        else:
            acc.append(i)
    return tuple(acc)


def inverse(word):
    return tuple(-i for i in reversed(word))


def generate(case):
    source = PACKET if case == "functions" else PACKET/"rational"
    sys.path.insert(0, str(source))
    import compress as h

    data = json.loads((source/"square.json").read_bytes())
    original, where = h.squares()
    nonempty = [j for j, w in enumerate(original) if cancel(w)]
    assert [list(cancel(original[j])) for j in nonempty] == data["A"]
    index = {j: i for i, j in enumerate(nonempty)}

    def route(triple, moves):
        path = list(triple)
        terms = []
        for p in moves:
            a, b = path[p:p+2]
            x, y = h.exchange(a, b)
            j, sign, offset = where[a, b, h.neg(y), h.neg(x)]
            terms.append((j, sign, h.nf(offset + tuple(reversed(path[:p])))))
            path[p:p+2] = [x, y]
        return path, terms

    equations = []
    incident = defaultdict(list)

    def equation(terms, old=None):
        # Each row represents sum n*D_j*g = D_old, or zero for a cube.
        acc = Counter()
        for j, n, g in terms:
            if j in index:
                acc[j, g] += n
        row = tuple((j, n, g) for (j, g), n in acc.items() if n)
        freq = Counter(j for j, n, g in row)
        pivots = {j for j, n, g in row if freq[j] == 1 and abs(n) == 1}
        if not pivots:
            return
        for j in freq:
            incident[j].append(len(equations))
        equations.append((row, old, set(freq), pivots))

    for i, w in enumerate(data["R"]):
        equation(h.reduce(w, where), i)
    visited = set()
    for colors in combinations(range(1, 6), 3):
        for marked in h.allmarked(tuple(reversed(colors))):
            triple = h.canonical(marked)[0]
            if triple in visited:
                continue
            visited.add(triple)
            left, a = route(triple, (0, 1, 0))
            right, b = route(triple, (1, 0, 1))
            assert left == right
            equation(a + [(j, -n, g) for j, n, g in b])

    def propagate(known, pending):
        known = set(known)
        order = []
        queue = deque(pending)
        while queue:
            t = queue.popleft()
            row, old, support, pivots = equations[t]
            needed = support-known
            if len(needed) != 1:
                continue
            j, = needed
            if j not in pivots:
                continue
            known.add(j)
            order.append((j, t))
            queue.extend(incident[j])
        return known, order

    def close(initial):
        return propagate(initial, range(len(equations)))

    keep = []
    while True:
        known, _ = close(keep)
        if len(known) == len(index):
            break
        # Prefer the largest immediate closure. Break ties by the number
        # of incidences on three-unknown equations, then length and index.
        count = [len(row[2]-known) for row in equations]

        def score(j):
            reached, _ = propagate(known | {j}, incident[j])
            new = reached - known
            near = sum(count[t] == 3 for k in new for t in incident[k])
            return len(new), near, -len(original[j]), -j

        keep.append(max(set(nonempty)-known, key=score))
    for j in list(reversed(keep)):
        if len(close(set(keep)-{j})[0]) == len(index):
            keep.remove(j)

    def spelling(g):
        # Matrix products use the reverse of the chronological slot order.
        return cancel(i for a in reversed(g) for i in h.word(a))

    reached, _ = close(keep)
    assert reached == set(nonempty)

    # Among the unit pivots minimise an upper bound on the number of
    # translated leaves, then depth, then the equation number. The second
    # coordinate strictly increases along dependencies of a selected proof.
    best = {j: (1, 0, -1) for j in keep}
    changed = True
    while changed:
        changed = False
        for t, (row, old, support, pivots) in enumerate(equations):
            for j in sorted(pivots):
                if j in keep or not (support-{j}) <= best.keys():
                    continue
                leaves = int(old is not None)
                depth = 1
                for a, n, _ in row:
                    if a == j:
                        continue
                    leaves += abs(n)*best[a][0]
                    depth = max(depth, 1+best[a][1])
                score = (leaves, depth, t)
                if j not in best or score < best[j]:
                    best[j] = score
                    changed = True
    assert set(best) == reached
    order = [(j, best[j][2]) for j in sorted(best, key=lambda a: (best[a][1], a))
             if j not in keep]
    steps = []
    for j, t in order:
        row, old, _, _ = equations[t]
        sign, g = next((s, u) for a, s, u in row if a == j)
        prefix = inverse(spelling(g))
        rhs = [] if old is None else [(-1-old, sign, prefix)]
        rhs.extend((index[a], -sign*n, cancel(prefix+spelling(b)))
                   for a, n, b in row if a != j)
        steps.append([index[j], rhs])
    print(case, len(visited), "cube orbits,", len(keep), "seeds,", len(steps), "pivots")
    return {"keep": [index[j] for j in keep], "steps": steps}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--case", choices=["functions", "gaussian"])
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Enable assertions")
    if args.case is None:
        # Keep the two separate raw.py / cubes.py implementations isolated.
        for case in ("functions", "gaussian"):
            sub = [sys.executable, "-IB", str(Path(__file__).resolve()), "--case", case]
            if args.out:
                sub.extend(["--out", str(args.out)])
            subprocess.run(sub, check=True)
        return
    name = args.case+".json"
    raw = json.dumps(generate(args.case), separators=(",", ":")).encode()
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        with (args.out/name).open("xb") as file:
            file.write(raw)
    else:
        assert raw == (HERE/name).read_bytes(), name
        print("MATCH", name)


if __name__ == "__main__":
    main()
