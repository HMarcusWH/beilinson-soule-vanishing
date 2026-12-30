"""Recheck the enumerated bar systems from support_tables.c by exact solves.

Run python -X utf8 -IB roadmap/support_extra.py tables.txt --engine ../Riemann-Encabulator-2
Optional --save FILE writes a coefficient certificate, --replay FILE compares it.
The C path supplies enumeration. A second exhaustive run is available using
--python N instead of a table file. See SHORT-EXTENSION.md.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")

B = runpy.run_path(str(Path(__file__).with_name("support_search.py")))
SF = B["SF"]


def selector():
    # Keep rational coefficients, even when the matrix entries belong to
    # a field of positive characteristic.
    from math import comb
    b = [Fraction((-1)**(l-1)*comb(4, l), l) for l in range(1, 5)]
    C = [[sum((-1)**(j-1)*comb(16, m-j)*j**(w-1) for j in range(1, m+1))
          for m in range(1, 5)] for w in range(1, 5)]
    for t in range(1, 5):
        assert sum(b[l-1]*l**t for l in range(1, 5)) == int(t == 1)
    mat = [list(map(Fraction, r))+[Fraction(int(i == 1))] for i, r in enumerate(C)]
    for i in range(4):
        for j in range(i, 4):
            if mat[j][i]:
                mat[j], mat[i] = mat[i], mat[j]
                break
        mat[i] = [x/mat[i][i] for x in mat[i]]
        for k in range(4):
            if k != i:
                mat[k] = [x-mat[k][i]*y for x, y in zip(mat[k], mat[i], strict=True)]
    a = [r[4] for r in mat]
    assert all(a) and all(b)
    assert [sum(x*y for x, y in zip(a, row, strict=True)) for row in C] == [0, 1, 0, 0]
    return a, b


def solve(v, engine):
    n, rem = divmod(len(v)-1, 20)
    assert not rem and n >= 1 and B["close"](v, n, []) == v
    words, faces, laws, inverse = B["tables"](n)
    inside = [tuple(v[j] for j in w) for w in words]
    m = {i: {} for i in range(n)}
    for i, hits in enumerate(faces):
        for j, f in enumerate(hits):
            r = tuple(v[z] for z in f)
            if all(r):
                SF["axpy"](m[i], {r: (-1)**j})
    assert any(0 in c for c in SF["cycles"](m, m))
    table = {}
    for a, b, c in laws:
        assert table.setdefault((v[a], v[b]), v[c]) == v[c]
    for i, x in enumerate(v):
        assert table.setdefault((x, v[inverse[i]]), 0) == 0
    letters = sorted(set(sum(inside, ())))

    def boundary(t):
        result = Counter()
        for i in range(6):
            if not i:
                f = t[1:]
            elif i == 5:
                f = t[:-1]
            else:
                x, y = t[i-1:i+1]
                z = table.get((x, y), -(x*len(v)+y))
                f = t[:i-1]+(z,)+t[i+1:]
            if all(f):
                result[f] += (-1)**i
        return {k: a for k, a in result.items() if a}

    def attempt(ts):
        order = sorted(ts)
        raw = [boundary(t) for t in order]
        rest = set(inside[1:])
        cols = [{k: c for k, c in d.items() if k not in rest} for d in raw]
        if n >= 7:
            # Remove columns that a private exterior row forces to zero.
            owners = {}
            for i, d in enumerate(cols):
                for k in d:
                    if k != inside[0]:
                        owners.setdefault(k, set()).add(i)
            live = set(range(len(cols)))
            queue = [k for k, a in owners.items() if len(a) == 1]
            while queue:
                a = owners[queue.pop()]
                if not a:
                    continue
                i, = a
                live.remove(i)
                for k in cols[i]:
                    if k == inside[0]:
                        continue
                    owners[k].remove(i)
                    if len(owners[k]) == 1:
                        queue.append(k)
            if not any(inside[0] in cols[i] for i in live):
                return None
            # Prefer short columns that share many rows. This only changes
            # pivot order. All actual boundary tests below remain exact.
            freq = Counter(k for d in cols for k in d)
            def priority(i):
                score = sum(Fraction(1, freq[k]) for k in cols[i])
                return len(cols[i]), score, i
            keep = sorted(live, key=priority)
            order, raw, cols = ([data[i] for i in keep] for data in (order, raw, cols))
        y = engine["_solve"](cols, {inside[0]: 1})
        if y is None:
            return None
        got = SF["combine"](raw, y)
        assert got[inside[0]] == 1 and set(got) <= set(inside)
        return [[order[i], str(c)] for i, c in sorted(y.items())]

    candidates = set()
    for w in inside:
        for i in range(5):
            for x in letters:
                candidates.add(w[:i]+(x,)+w[i:])
        for i in range(4):
            for (a, b), z in table.items():
                if a and b and z == w[i]:
                    candidates.add(w[:i]+(a, b)+w[i+1:])
    sol = attempt(candidates)
    if sol:
        return sol

    # If all letters are successive positive powers, try filling at once
    # among subdivisions of short segments of the same cyclic word.
    if n >= 8:
        from itertools import combinations
        for g in letters:
            powers = [0, g]
            while len(powers) <= 12:
                y = table.get((powers[-1], g), table.get((g, powers[-1])))
                if y is None or y in powers:
                    break
                powers.append(y)
            if set(letters) <= set(powers):
                N = max(sum(powers.index(x) for x in t) for t in inside)
                sub = set()
                for cuts in combinations(range(1, min(12, N)+1), 5):
                    parts = [b-a for a, b in zip((0,)+cuts, cuts)]
                    if max(parts) < len(powers):
                        sub.add(tuple(powers[i] for i in parts))
                sol = attempt(sub)
                if sol:
                    return sol

    if n >= 8:
        # Keep a^4 as an unevaluated face label if only a, a^2, a^3
        # are available. Group associativity identifies three cuts.
        for a in letters:
            b = table.get((a, a))
            c = table.get((b, a))
            if b and c and b in letters and c in letters:
                cuts = [(a, c), (c, a), (b, b)]
                if not any(t in table for t in cuts):
                    for t in cuts:
                        table[t] = -len(v)**2-a
        sol = attempt(candidates)
        if sol:
            return sol

    if n >= 8 and len(letters) <= 5:
        from itertools import product
        sol = attempt(product(letters, repeat=5))
        if sol:
            return sol

    # Include subdivisions along one signed sequence of powers.
    if n >= 8:
        names = sorted(set(v))
        while True:
            old = len(table)
            for x in names:
                for y in names:
                    xy = table.get((x,y))
                    if xy is None or xy < 0:
                        continue
                    table.setdefault((v[inverse[y]],v[inverse[x]]),v[inverse[xy]])
                    for z in names:
                        yz = table.get((y,z))
                        if yz is None or yz < 0:
                            continue
                        if (x,yz) in table:
                            table.setdefault((xy,z),table[x,yz])
                        if (xy,z) in table:
                            table.setdefault((x,yz),table[xy,z])
            if len(table)==old:
                break
        for g in names[1:]:
            chains = {}
            for r in [g,v[inverse[g]]]:
                chain = []
                z = r
                while z and z > 0 and z not in chains:
                    if r != g:
                        chain.append(z)
                    chains[z] = chain.copy()
                    if r == g:
                        chain.append(z)
                    z = table.get((z,r),0)
            if set(letters) <= set(chains):
                seg = {w[:-1]+(y,g) for w in inside for y in chains[w[-1]]}
                sol = attempt(seg)
                if sol:
                    return sol

    # A three-cycle of right multiplication on the three other letters.
    # This forces a^3 = 1 by associativity and left cancellation.
    a, = set.intersection(*(set(w) for w in inside))
    x, y, z = (x for x in letters if x != a)
    if table[x, a] != y:
        y, z = z, y
    assert (table[x, a], table[y, a], table[z, a]) == (y, z, x)
    h = v[inverse[a]]
    assert table.setdefault((a, a), h) == h
    assert table.setdefault((h, h), a) == a
    X = [x, y, z]
    assert set(table[a, u] for u in X) == set(X)
    assert h and h not in letters
    extra = {(a, u, a, t, a) for u in X for t in X}
    for l in (a, h):
        for u in X:
            for t in X:
                extra.add((u, l, a, t, a))
                extra.add((l, a, u, a, t))
    sol = attempt(extra)
    print("orbit extension", inside[0], len(sol) if sol else "failed", flush=True)
    return sol


def run(args):
    a, b = selector()
    print("selector", [str(x) for x in a], [str(x) for x in b], flush=True)
    checker = SF["engine"](args.engine)
    if args.python:
        tables = []

        def collect(v, n, engine):
            assert len(v) == 1+20*n
            tables.append(v)
            return "recorded", 0
        print(B["search"](args.python, checker, eliminate=collect)[0], flush=True)
        if args.path:
            assert tables == [tuple(map(int, x.split())) for x in args.path.read_text().splitlines()]
            print("all C and Python leaves agree in order", flush=True)
    else:
        if not args.path:
            raise ValueError("supply either a table file or --python N")
        tables = [tuple(map(int, x.split())) for x in args.path.read_text().splitlines()]
    assert len(set(tables)) == len(tables)
    print("leaves", len(tables), flush=True)
    digest = sha256(b"".join(bytes(t) for t in tables)).hexdigest()
    print("digest", digest, flush=True)
    witnesses, costs, missing = [], Counter(), []
    for i, v in enumerate(tables):
        sol = solve(v, checker)
        if sol is None:
            missing.append(i)
            continue
        costs[len(sol)] += 1
        witnesses.append([v, sol])
    print("cost distribution", dict(sorted(costs.items())), "unfilled", missing)
    assert not missing and B["homotopy"]() == (52, 23)
    report = dict(sha256=digest, systems=witnesses, weight=list(map(str, a)), block=list(map(str, b)))
    s = json.dumps(report, separators=(",", ":"), sort_keys=True)+"\n"
    if args.replay:
        assert args.replay.read_text(encoding="utf-8") == s
        print("replay ok")
    if args.save:
        with args.save.open("x", encoding="utf-8", newline="\n") as f:
            f.write(s)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("path", nargs="?", type=Path)
    p.add_argument("--python", type=int)
    p.add_argument("--engine", type=Path, default=Path("../Riemann-Encabulator-2"))
    p.add_argument("--replay", type=Path)
    p.add_argument("--save", type=Path)
    run(p.parse_args())
