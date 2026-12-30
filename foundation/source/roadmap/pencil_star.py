"""One noncyclic root pencil, all markings and all satellite triples.

python -X utf8 -IB roadmap/pencil_star.py [--size 4|5|6] --engine ../Riemann-Encabulator-2

Use reduction with both quadratic trace and anti-trace to rule out identifications.
The true positive matches follow from the common residual pairs. See
MIXED-LIFTS.md. No conclusion of vanishing outside the specified rows.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")

L = runpy.run_path(str(Path(__file__).with_name("mixed_lifts.py")))
C, CC, lin = (L[k] for k in ("C", "CC", "lin"))
plus = lru_cache(maxsize=131072)(C["add"].__wrapped__)
zero, minus, parity = C["O"], C["neg"], L["parity"]
O = (zero, zero)


def add(a, b):
    # The formulas on y^2=x^3-x+1 and y^2=x^3-x-1 coincide.
    return plus(a[0], b[0]), plus(a[1], b[1])


def neg(a):
    return minus(a[0]), minus(a[1])


def sub(x, y):
    return add(x, neg(y))


def total(points):
    m = O
    for z in points:
        m = add(m, z)
    return m


def twice(x):
    return add(x, x)


def charts(n):
    roots = C["ROOTS"] + ((83719172, 448874677, 467415334),
                          (249639928, 258452289, 491916966))
    values = C["VALUES"] + (7, 14)
    rows = [tuple((x, c) for x in r) for r, c in zip(roots[:n], values[:n], strict=True)]
    assert C["pencil"](zero, rows)
    # A and Q are lists of (row, selected slot), ordered by row.
    def marked(k):
        for J in combinations(range(n), k):
            for slots in product(range(3), repeat=k):
                yield tuple(zip(J, slots, strict=True))
    def mark(a):
        return rows[a[0]][a[1]]
    def pair(a):
        i, j = a
        return rows[i][:j]+rows[i][j+1:]
    def encode(z):
        return plus(z, z), zero
    def trace(r):
        return tuple(encode(z) for z in r)
    main = tuple(map(trace, rows))
    secondary, sums, aux = {}, {}, {}
    for A in marked(3):
        m = minus(C["total"](mark(a) for a in A))
        assert m != zero
        g = C["complete"](tuple(pair(a) for a in A), m)
        assert C["pencil"](m, g)
        secondary[A] = g
        sums[A], aux[A] = m, {}
    split = 0
    for Q in marked(4):
        p = minus(C["total"](mark(a) for a in Q))
        checks = []
        for j, a in enumerate(Q):
            A = Q[:j]+Q[j+1:]
            Y = C["residual"](sums[A], secondary[A], mark(a), trace=True)
            assert total(Y) == encode(p)
            checks.append(sorted(Y))
            aux[A][Q] = Y+(encode(mark(a)),)
        assert len(set(map(tuple, checks))) == 1
        split += checks[0][0][1] == zero
    return main, {A: tuple(map(trace, g)) for A, g in secondary.items()}, aux, split


def normalize(r):
    # Already centered. Row permutations and inversion both carry signs.
    u = tuple(tuple(sorted(a)) for a in r)
    v = tuple(tuple(sorted(map(neg, a))) for a in r)
    assert len(set(u)) == len(u)
    pos, rev = tuple(sorted(u)), tuple(sorted(v))
    assert pos != rev
    return (pos, parity(u)) if pos < rev else (rev, -parity(v))


def center(row):
    m = total(row)
    return tuple(sub(add(x, twice(x)), m) for x in row)


def templates():
    # Build multiplier rows acting on the two slots per fibre and their common row sum.
    points = {}
    out = []
    for G, sign in L["universal"]().items():
        m = CC["total"](G[0])
        def idx(v):
            z = tuple(3*x-y for x, y in zip(v, m, strict=True))
            assert sum(z) % 3 == 0
            a = z + (-sum(z)//3,)
            return points.setdefault(a, len(points))
        out.append((tuple(tuple(idx(v) for v in r) for r in G), sign))
    forms = [tuple(i if c > 0 else i+7 for i, c in enumerate(a) for _ in range(abs(c)))
             for a in points]
    return forms, out


def orbit(u, template):
    x = sum((r[:2] for r in u), ()) + (total(u[0]),)
    x += tuple(map(neg, x))
    forms, masks = template
    pts = [total(x[i] for i in v) for v in forms]
    for g, sign in masks:
        v = tuple(tuple(pts[i] for i in r) for r in g)
        w, c = normalize(v)
        yield w, c*sign


def columns(root, secondary, aux):
    # Locations at the root and all satellite pencils, including mixed triples.
    positions = {}
    columns = {}
    def add_rows(t, vals):
        for p in combinations(vals, 3):
            positions[t, p] = tuple(vals[x] for x in p)
    add_rows((), dict(enumerate(root)))
    for A, g in secondary.items():
        add_rows(A, {**dict(enumerate(g)), **aux[A]})
    for A, extra in aux.items():
        for q in extra:
            if q in columns:
                continue
            col = {}
            base = tuple(i for i, _ in q)
            for s, d in L["delete"](base):
                col[(), d] = s
            for c, t in L["delete"](q):
                for s, d in L["delete"]((0, 1, 2, q)):
                    col[t, d] = c*s
            assert len(col) == 20
            columns[q] = col
    return positions, list(columns.values())


def matrix(n):
    root, secondary, aux, split = charts(n)
    rows, cols = columns(root, secondary, aux)
    assert len(cols) == 81*comb(n, 4)
    assert len(rows) == comb(n, 3)*(1+27*comb(3*n-6, 3))
    # A coarser reduction orbit suffices if all projected switches preserve
    # their signs and the only coincidences are the predicted ones.
    keys = {}
    D, pairs = {}, {}
    for x, g in rows.items():
        g = tuple(map(center, g))
        k, s = normalize(g)
        assert k not in keys
        keys[k] = (x, s)
        D[x] = {}
        for a, pr in L["delete"](g):
            k, t = normalize(pr)
            D[x][0, pairs.setdefault(k, len(pairs))] = a*t
    assert len(pairs) == comb(n, 2) + len(secondary)*comb(3*n-6, 2)
    tpl = templates()
    seen, counts = set(), Counter()
    for x, g in rows.items():
        if x in seen:
            continue
        block = {}
        for k, c in orbit(g, tpl):
            if k in keys:
                y, s = keys[k]
                assert block.setdefault(y, s*c) == s*c
        assert block[x] == 1 and not (set(block) & seen)
        seen.update(block)
        number = sum(counts.values())
        counts[len(block)] += 1
        for y, v in block.items():
            D[y][1, number] = v
    assert len(seen) == len(rows)
    assert counts[28] == comb(n, 3) and counts[2] == 6*len(cols)
    assert set(counts) == {1, 2, 28}
    return rows, cols, D, split, dict(counts)


def check(n, engine):
    rows, cols, D, split, blocks = matrix(n)
    codes = {k: i for i, k in enumerate(rows)}
    A = [{codes[x]: v for x, v in c.items()} for c in cols]
    d = {codes[x]: f for x, f in D.items()}
    result = engine["coverage"](list(d), A, d)
    assert result["wanted"] == result["covered"] == len(cols)
    assert len(rows) == result["rank_W"]+len(cols)
    bad = dict(A[0])
    bad[next(iter(bad))] *= -1
    try:
        engine["coverage"](list(d), [bad], d)
    except engine["Rejected"] as e:
        assert "outside the kernel" in str(e)
    else:
        raise AssertionError("corrupted quartic accepted")
    return dict(n=n, split=split, blocks=blocks, **result)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path, default=Path("../Riemann-Encabulator-2"))
    p.add_argument("--size", type=int, default=4, choices=[4, 5, 6])
    args = p.parse_args()
    print(check(args.size, CC["SF"]["engine"](args.engine)))
