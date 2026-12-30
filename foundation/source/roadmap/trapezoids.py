"""Exact chart and interpolation checks for TRAPEZOIDS.md.

python -X utf8 -IB roadmap/trapezoids.py --engine ../RE2-alpha11

Use Fraction coordinates. The two calculations of the moment use the
three-variable formula and projective deletion, respectively.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt, prod
from pathlib import Path
import runpy
import json

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(c, j, a):
    if a:
        c[j] += a
        if not c[j]:
            del c[j]


def sym(c, pts, a=1):
    if all(pts):
        add(c, tuple(sorted(map(abs, pts))), a*prod(1 if i > 0 else -1 for i in pts))


def symbol(c, t, a):
    if t:
        add(c, abs(t), a if t > 0 else -a)


def Q(x, y, z):
    a, b, c = x*x, y*y, z*z
    return ((1+a+b+c)**2-4*(a*b+b*c+c*a))/(8*x*y*z)


@cache
def moment(x, y, z):
    c = Counter()
    if x*y*z:
        symbol(c, Q(x, y, z), 1)
        for a, b, d in ((x, y, z), (y, z, x), (z, x, y)):
            for u in (-1, 1):
                symbol(c, (1+(a+u*b)**2-d*d)/(2*d), u)
        for u, v, w in product((-1, 1), repeat=3):
            symbol(c, u*x+v*y+w*z, u*v*w)
    return c


def sub(a, b):
    return a[0]-b[0], a[1]-b[1]


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def div(a, b):
    r, i = b
    u, v = mul(a, (r, -i))
    return u/(r*r+i*i), v/(r*r+i*i)


def det(a, b):
    return (F(1), F(0)) if a is None else (F(-1), F(0)) if b is None else sub(a, b)


def cross(a, b, c, d):
    return div(mul(det(d, b), det(c, a)), mul(det(d, a), det(c, b)))


def direct(T):
    c = Counter()
    for i in range(5):
        x = cross(*(T[:i]+T[i+1:]))
        y = sub((1, 0), x)
        for f, u in ((x, 1), (y, -1), (div(y, x), 1)):
            if f[1]:
                symbol(c, f[0]/f[1], u*(-1)**i)
    return c


def table(x, y, z):
    return (None, (z-x, F(0)), (z+x, F(0)), (-y, F(1)), (y, F(1)))


def root(x):
    y = F(isqrt(x.numerator), isqrt(x.denominator))
    return y if y*y == x else None


def charts(T):
    # All choices of the real triple and rational solutions for t.
    for I in combinations(range(5), 3):
        J = I+tuple(i for i in range(5) if i not in I)
        sign = (-1)**sum(i > j for i, j in combinations(J, 2))
        a, b, c, u, v = [T[i] for i in J]
        r, s = cross(a, b, c, u)
        p, q = cross(a, b, c, v)
        if s*q <= 0:
            continue
        w1 = F(1 if s > 0 else -1)
        if s < 0:
            r, s, p, q = -r, -s, -p, -q
        x, y, z = q-s, 2*(s*p-q*r), q*(r*r+s*s)-s*(p*p+q*q)
        if not x:
            assert y
            roots = (None, -z/y)
        else:
            d = root(y*y-4*x*z)
            if d is None:
                continue
            assert d
            roots = ((-y+d)/(2*x), (-y-d)/(2*x))
        for t in roots:
            def change(a):
                if t is None:
                    return a
                if a is None:
                    return F(0), F(0)
                return None if a == (t, 0) else div((-1, 0), (a[0]-t, a[1]))

            ru, su = change((r, s))
            rv, sv = change((p, q))
            assert su == sv and su > 0
            h = (rv-ru)/(2*su)
            X = [change(pt) for pt in (None, (F(0), F(0)), (w1, F(0)))]
            Y = [None if w is None else (2*w[0]-ru-rv)/(2*su) for w in X]
            out = Counter()
            for a, b in zip(Y, Y[1:]+Y[:1], strict=True):
                if a is not None and b is not None:
                    sym(out, ((b-a)/2, h, (a+b)/2), sign)
            yield out


def evaluate(Z):
    c = Counter()
    for p, n in Z.items():
        for j, a in moment(*p).items():
            add(c, j, a*n)
    return c


def reflect(x, y, z):
    assert x != z
    a, b = (z-x)/2, (z+x)/2
    k = (1+y*y)/(z*z-x*x)
    h = Counter()
    sym(h, (x, y, z))
    sym(h, (x*k, y, z*k), -1)
    sym(h, (a, y, a))
    sym(h, (b, y, b), -1)
    assert Q(x*k, y, z*k) == Q(x, y, z)
    assert not evaluate(h)
    return h


def rankof(rank, rows):
    ids = {x: i for i, x in enumerate(sorted(set().union(*rows)))}
    return rank([{ids[k]: v for k, v in r.items()} for r in rows])


def lift(U, rel, outside, project, dim):
    # First independent relations beyond the first-generation span.
    # cycles() yields just the columns with a dependence on earlier ones.
    kernels = list(sf["cycles"](U, {p: moment(*p) for p in U}))
    assert len(kernels) == dim
    full = rel+kernels
    elim = {max(k) for k in sf["cycles"](range(len(full)), full)}
    gaps = [r for i, r in enumerate(kernels, len(rel)) if i not in elim]
    assert len(elim)+dim == len(full)
    # Finite columns in the second generation with all exterior entries zero.
    good, comb = [], []
    for z in sf["cycles"](range(len(project)), project):
        w = sf["combine"](outside, z)
        if w:
            assert set(w) <= set(U)
            good.append(w)
            comb.append(z)
    assert rankof(rank, good) == dim
    ids = {x: j for j, x in enumerate(U)}

    def col(d):
        return {ids[x]: n for x, n in d.items()}

    def wire(d):
        return [[j, str(n)] for j, n in sorted(d.items())]

    report = []
    cols = list(map(col, good))
    for target in gaps:
        v = checker["_solve"](cols, col(target))
        assert v
        coeff = sf["combine"](comb, v)
        assert sf["combine"](outside, coeff) == target
        broken = coeff.copy()
        broken[min(coeff)] *= -1
        assert sf["combine"](outside, broken) != target
        report.append({"cycle": wire(col(target)), "columns": wire(coeff)})
    return report


def larger(U, rank, rel, dim):
    outside = []
    for p in U:
        for x, y, z in sorted(set(permutations(p))):
            if x < z:
                relation = reflect(x, y, z)
                if relation:
                    outside.append(relation)
        for expression in charts(table(*p)):
            add(expression, p, -1)
            assert not evaluate(expression)
            if expression:
                outside.append(expression)
    valid = set(U)
    project = [{t: n for t, n in w.items() if t not in valid} for w in outside]
    r = tuple(rankof(rank, matrix) for matrix in (outside, project))
    print("ext", len(outside), len(set().union(*outside)), "ranks", r,
          "gap", len(U)-rankof(rank, [moment(*p) for p in U])-r[0]+r[1])

    assert r[0]-r[1] == dim
    return lift(U, rel, outside, project, dim)


def test(rank, size):
    basis = set(combinations_with_replacement(map(F, range(1, size+1)), 3))
    moves, changes = [], []
    for p in sorted(basis):
        assert direct(table(*p)) == moment(*p)
        for x, y, z in sorted(set(permutations(p))):
            if x < z:
                relation = reflect(x, y, z)
                if relation:
                    moves.append(relation)
        for expression in charts(table(*p)):
            add(expression, p, -1)
            assert not evaluate(expression)
            if expression:
                changes.append(expression)
    rel = moves+changes
    U = sorted(basis.union(*rel))
    for p in U:
        assert direct(table(*p)) == moment(*p)
    r = tuple(rankof(rank, matrix) for matrix in
              ([moment(*p) for p in U], moves, changes, rel))
    assert r[0]+r[-1] <= len(U)
    reports = larger(U, rank, rel, len(U)-r[0])
    assert len(reports) == len(U)-r[0]-r[-1]
    print('lift supports', [len(r['columns']) for r in reports])
    print("basis", len(basis), "variables", len(U),
          "rows", len(moves), len(changes),
          "ranks", r, "gap", len(U)-r[0]-r[-1])
    return reports


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--engine", type=Path, default=Path("../RE2-alpha11"))
    cert = arg.add_mutually_exclusive_group()
    cert.add_argument("--write", type=Path)
    cert.add_argument("--replay", type=Path)
    opt = arg.parse_args()
    sf = runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))
    checker = sf["engine"](opt.engine)
    rank = checker["rank"]
    out = {str(size): test(rank, size) for size in (3, 5, 7)}
    if opt.write:
        with opt.write.open("x", encoding="utf-8", newline="") as stream:
            stream.write(json.dumps(out, separators=(",", ":"), sort_keys=True)+"\n")
    if opt.replay:
        assert json.loads(opt.replay.read_text(encoding="utf-8")) == out
        print("replay ok")
