"""Expand the logarithmic rectangle identities of LOG-PERIODS.md.

python -X utf8 -IB roadmap/log_periods.py
python -X utf8 -IB roadmap/log_periods.py --engine ../Riemann-Encabulator-2

Use integer linear forms for every unprojected axis and every sigma
argument. Verify (4), (5), (8), the residual rows and a sign control.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).resolve().parent))

from elliptic_lift import T, U, V, A, B, ZERO, rectangle, tensor
from split_fillings import engine, parity


def put(out, x, v, c):
    assert x != ZERO and v != ZERO
    out[min(x, -x), min(v, -v)] += c*(1 if x < -x else -1)


def marking(out, weight, poles, pair, mark, other):
    p, q = poles
    for z in pair:
        for sign, args in [(1, (q-p, z-mark, z+mark-p-q)),
                           (-1, (z-p, z-q, mark-p, mark-q))]:
            for arg in args:
                for x in (z-other, mark-other):
                    put(out, x, arg, weight*sign)


def ordered(t, a, b, c, d):
    residual, old = rectangle(t, a, b, c, d)
    om = Counter()
    for x, i, r in [(a, c, 1), (c, a, -1)]:
        for y, j, s in [(b, d, 1), (d, b, -1)]:
            left, right = (ZERO, x), (t, t-y)
            marking(om, r*s, left, right, t-j, i)
            marking(om, r*s, right, left, i, t-j)
    return residual, om, old


def triangle(t, x, y, z):
    d = x+y+z
    cols, formula = [], Counter()
    for _ in range(3):
        cols.append(ordered(t, t-x, t-y, t-z, d))
        for e, h in [(x+y, 2), (x+y-t, 2), (z, -2)]:
            for j, r in [(y+z, 1), (x+z, -1), (y, -1), (x, 1)]:
                put(formula, e, j, h*r)
                put(formula, e, j-t, -h*r)
        x, y, z = y, z, x
    assert signed([(1, c) for c in cols], 1) == formula
    return cols


def signed(cols, slot):
    out = Counter()
    for w, c in cols:
        for k, v in c[slot].items():
            out[k] += w*v
    return out


def clean(d):
    return {k: v for k, v in d.items() if v}


def quad(t, x, y, z, w):
    cols = []
    for i in range(4):
        args = [x, y, z, w]
        args.pop(i)
        cols.extend(((-1)**i, col) for col in triangle(t, *args))
    assert not clean(signed(cols, 0))
    alt = Counter()
    for p in permutations(range(4)):
        h, i, j, k = ([x, y, z, w][r] for r in p)
        for a in (h+i, h+i-t):
            for b, d in [(i+j, 1), (i+j-t, -1)]:
                put(alt, a, b, -2*parity(p)*d)
    direct = signed(cols, 1)
    assert direct == alt
    rhs = Counter()
    S = x+y+z+w
    for p in permutations(range(3)):
        l, n, _ = ([x+y, x+z, x+w][r] for r in p)
        for L in (l, S-l):
            for N in (n, S-n):
                for a in (L, L-t):
                    for b, d in [(N, 1), (N-t, -1)]:
                        put(rhs, a, b, 2*parity(p)*d)
    assert direct == rhs and len(rhs) == 96
    return cols, rhs


def loop():
    cols, target = [], Counter()
    for p, q in [(T, U), (U, V), (V, T)]:
        for a, b, sign in [(p, q, 1), (q, p, -1)]:
            cols.extend((sign, c) for c in triangle(a, a-A, a-B, b))
        for x, w in [(A, -12), (B, 12)]:
            for arg, v in [(x, 1), (p+q-x, 1), (p-x, -1), (q-x, -1)]:
                tensor(target, w*v, p-q, arg)
    assert not clean(signed(cols, 0))
    projected = Counter()
    for (x, v), w in signed(cols, 1).items():
        tensor(projected, w, x, v)
    assert projected == target
    assert projected == Counter({k: -v for k, v in signed(cols, 2).items()})
    return cols, projected


def run(root=None):
    cols, rhs = quad(T, A, B, U, V)
    bad = [(-cols[0][0], cols[0][1])] + cols[1:]
    assert clean(signed(bad, 0)) and signed(bad, 1) != rhs
    loopcols, linear = loop()
    if root is not None:
        solve = engine(root)["_solve"]
        for terms, goal, project in [(cols, rhs, False), (loopcols, linear, True)]:
            mat = []
            for sign, (res, raw, _) in terms:
                col = {(0, k): c for k, c in res.items() if c}
                if project:
                    raw0 = Counter()
                    for (x, v), w in raw.items():
                        tensor(raw0, w, x, v)
                else:
                    raw0 = raw
                col.update({(1, k): c for k, c in raw0.items() if c})
                mat.append(col)
            goal = {(1, k): c for k, c in goal.items() if c}
            assert solve(mat, goal) is not None
            first = next(iter(goal))
            goal[first] *= -1
            assert solve(mat, goal) is None
    return len(cols), len(clean(rhs)), len(loopcols), len(clean(linear))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path)
    print("rectangle columns and nonzero coordinates", run(p.parse_args().engine))
