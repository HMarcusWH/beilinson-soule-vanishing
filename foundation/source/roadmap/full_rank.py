"""Finite part of the full-rank moving theorem. Run from the checkout.

python -X utf8 -IB roadmap/full_rank.py --engine ../Riemann-Encabulator-2
Add --direct to enumerate every sum again without orbit acceleration.
The subspaces are over Q. No points of an elliptic curve are sampled.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import runpy

from flint import fmpz_mat

if not __debug__:
    raise RuntimeError("Enable assertions")

C = runpy.run_path(str(Path(__file__).with_name("cubic_circuits.py")))
add, neg, sub, total = (C[s] for s in ["add", "neg", "sub", "total"])
AXES = tuple(tuple(int(i == j) for j in range(6)) for i in range(6))
START = tuple((x, y, neg(add(x, y))) for x, y in zip(AXES[::2], AXES[1::2]))
SWAPS = ((0, 1), (1, 2))


def scale(k, x):
    return tuple(k*a for a in x)


def primitive(x):
    d = gcd(*x)
    return tuple(a//d for a in x)


def span(rows):
    if not rows:
        return ()
    a, d, k = fmpz_mat(list(rows)).rref()
    if k == 6:
        return AXES
    return tuple(primitive(tuple(int(x)*(1 if d > 0 else -1) for x in row))
                 for row in a.tolist()[:k])


def perp(rows):
    a = span(rows)
    piv = [next(i for i, t in enumerate(r) if t) for r in a]
    v = []
    for i in range(6):
        if i not in piv:
            t = [0]*6
            t[i] = 1
            for j, r in zip(piv, a, strict=True):
                t = [v*r[j] for v in t]
                t[j] = -r[i]*(t[i]//r[j])
            v.append(tuple(t))
    return span(v)


def centered(w):
    # Three times each centered coordinate.
    m = total(w[0])
    return tuple(tuple(sub(scale(3, u), m) for u in row) for row in w)


def charts_and_tests():
    charts, edges = C["graph"]()
    nodes = {0: C["normalize"](START)[0]}
    forms, pairs, other, slots = {}, {}, {}, {}
    for i, ch in enumerate(charts):
        w = nodes[i]
        arr = forms[i] = centered(w)
        assert span(tuple(v for row in arr for v in row)) == AXES
        pairs[i] = [perp(tuple(y for j, row in enumerate(arr) if j != h for y in row[:2]))
                    for h in range(3)]
        for pick, j in ch.items():
            dest = C["normalize"](C["switch"](w, pick))[0]
            assert nodes.setdefault(j, dest) == dest
            slots[i, j] = pick
            x = tuple(row[k] for row, k in zip(arr, pick, strict=True))
            d = tuple(sub(row[k-1], row[k-2]) for row, k in zip(arr, pick, strict=True))
            a = tuple(perp((d[h], total(x), sub(x[h-1], x[h-2]))) for h in range(3))
            key = tuple(sorted((i, j)))
            assert len(set(a)) == 3 and set(other.setdefault(key, a)) == set(a)
    return edges, forms, pairs, other, slots


def dot(x, y):
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]+x[3]*y[3]+x[4]*y[4]+x[5]*y[5]


def symmetries(basic):
    def swap(a, i, j):
        b = list(a)
        b[i], b[j] = b[j], b[i]
        return tuple(b)
    arrays = [swap(START, i, j) for i, j in SWAPS]
    for h in range(3):
        for i, j in SWAPS:
            b = list(START)
            b[h] = swap(b[h], i, j)
            arrays.append(tuple(b))
    arrays.append(C["switch"](START, (0, 0, 0)))
    for a in arrays:
        m = tuple(x for row in centered(a) for x in row[:2])
        assert span(m) == AXES
        def act(s, mat=m):
            return span(tuple(tuple(dot(v, x) for v in mat) for x in s))
        # Sufficient for the acceleration. We use no transitivity assertion.
        assert {act(s) for s in basic} == basic
        yield act


def lattice(basic, direct=False):
    """Enumerate all proper sums, including the zero subspace."""
    actions = [] if direct else list(symmetries(basic))
    known, queue = {()}, [()]
    for a in queue:
        for b in sorted(basic):
            c = span(a+b)
            if c in known or c == AXES:
                continue
            known.add(c)
            queue.append(c)
            orbit = [c]
            for w in orbit:
                for act in actions:
                    z = act(w)
                    if z not in known:
                        orbit.append(z)
                        known.add(z)
    return known


def connected(vertices, edges):
    graph = {i: [] for i in vertices}
    for i, j in edges:
        graph[i].append(j)
        graph[j].append(i)
    queue = [min(vertices)]
    seen = set(queue)
    for i in queue:
        for v in graph[i]:
            if v not in seen:
                queue.append(v)
                seen.add(v)
    return seen == vertices


def marked_positions(form, equation):
    matches = []
    for i, j in combinations(range(3), 2):
        for a, x in enumerate(form[i]):
            for b, y in enumerate(form[j]):
                if span((sub(x, y),)) == equation:
                    matches.append(((i, a), (j, b)))
    (pair,) = matches
    return pair


def check(engine=None, direct=False):
    edges, forms, pairs, other, slots = charts_and_tests()
    basic = {t for d in (pairs, other) for ls in d.values() for t in ls}
    assert Counter(map(len, basic)) == {2: 120, 3: 270}
    # In a frame of three rows, which of the row planes are contained
    # in the sum of two of them? Used for the dimension argument.
    all_planes = {t for t in basic if len(t) == 2}
    for frame in pairs.values():
        for p, q in combinations(frame, 2):
            h = span(p+q)
            assert len(h) == 4
            assert {u for u in all_planes if span(h+u) == h} == {p, q}
    flats = lattice(basic)
    assert Counter(map(len, flats)) == {0: 1, 2: 120, 3: 270, 4: 381, 5: 63}
    if direct:
        assert lattice(basic, True) == flats
    print("Proper sums", len(flats), flush=True)
    dist = Counter()
    seen = set()
    for a in sorted(flats):
        k = perp(a)
        assert len(a)+len(k) == 6 and perp(k) == a
        live = {s for s in basic if all(dot(x, y) == 0 for x in s for y in k)}
        assert span(tuple(x for s in live for x in s)) == a
        active = {i: sum(h in live for h in tests) for i, tests in pairs.items()}
        good = {i for i in active if not active[i]}
        cost = {e: sum(h in live for h in other[e]) for e in edges}
        if good:
            degree = Counter()
            links = []
            for i, j in edges:
                if cost[i, j]:
                    continue
                degree[i] += int(j in good)
                degree[j] += int(i in good)
                if i in good and j in good:
                    links.append((i, j))
            ds = [degree[i] for i in active if i not in good]
            assert not ds or min(ds) >= 18
            test = good
        else:
            assert len(k) == 1 and set(active.values()) == {1}
            mark = {i: marked_positions(f, k) for i, f in forms.items()}
            fixed = {(i, j) for (i, j), slot in slots.items()
                     if all(slot[h] != b for h, b in mark[i])}
            assert {(j, i) for i, j in fixed} == fixed
            links = [(i, j) for i, j in edges if (i, j) in fixed]
            assert len(links) == 240 and not any(cost[e] for e in links)
            ds, test = [], set(forms)
        assert connected(test, links)
        key = (len(a), len(good), sum(t == 1 for t in active.values()),
               sum(t == 2 for t in active.values()), min(ds, default=0), len(links))
        dist[key] += 1
        if engine and key not in seen:
            z = {i: {0: 1} for i in test}
            columns = [{i: 1, j: -1} for i, j in links]
            result = engine["coverage"](sorted(test), columns, z)
            assert result["rank_A"] == len(test)-1 and not result["missing"]
            wrong = {i: 1 for i in columns[0]}
            try:
                engine["coverage"](sorted(test), [wrong], z)
            except engine["Rejected"] as error:
                assert "outside the kernel" in str(error)
            else:
                raise AssertionError("incorrect orientation accepted")
        seen.add(key)
    print("count dim free-of-ties one two choices edges")
    for key, n in sorted(dist.items()):
        print(n, *key)
    return dist


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--engine", type=Path)
    ap.add_argument("--direct", action="store_true")
    args = ap.parse_args()
    check(C["SF"]["engine"](args.engine) if args.engine else None, args.direct)
