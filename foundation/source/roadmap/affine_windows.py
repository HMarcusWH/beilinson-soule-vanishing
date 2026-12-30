"""Two bounded families for the affine equation in AFFINE-WINDOWS.md.

python -X utf8 -IB roadmap/affine_windows.py
python -X utf8 -IB roadmap/affine_windows.py --full --engine ../Riemann-Encabulator-2
Evaluate scalar permutations and face signs, then test finite incidence
over the rationals. Some label fields in these checks are finite. The proof
using fresh labels is for an infinite field and does not rely on these ranks.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")

SF = runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))
axpy = SF["axpy"]


def independent(columns):
    pivots = {}
    out = []
    for c in columns:
        v = {i: Q(a) for i, a in c.items()}
        while v:
            p = min(v)
            if p not in pivots:
                pivots[p] = {i: a/v[p] for i, a in v.items()}
                out.append(c)
                break
            axpy(v, pivots[p], -v[p])
    return out


class Labels:
    def __init__(self, p=None):
        self.p = p

    def red(self, x):
        return Q(x) if self.p is None else x % self.p

    def frac(self, x, y):
        return Q(x, y) if self.p is None else x*pow(y, -1, self.p) % self.p

    def key(self, r, c):
        assert r not in (0, 1, c) and c not in (0, 1)
        a, b = self.frac(r-c, c*(r-1)), self.frac(r-c, r-1)
        assert a not in (0, 1, b) and b not in (0, 1)
        assert self.coordinates(a, b) == (r, c)
        return a, b

    def coordinates(self, a, b):
        return self.frac(b*(a-1), a*(b-1)), self.frac(b, a)

    def convert(self, g, h):
        a, b = self.key(self.frac(g, g-1), self.frac(1, 1-h))
        assert a == self.red(1-g*h)
        return a, b

    def trades(self, units):
        # Both formulas expanded independently of the face tests.
        for u, v in product(units, repeat=2):
            patterns = [[(u,v,1), (v,u,-1), (1,u,1), (1,v,-1), (u,1,-1), (v,1,1)]]
            for w in units:
                patterns.append([(self.red(i*x), self.red(j*y), a*b*c)
                                 for i, a in ((1,-1), (u,1))
                                 for j, b in ((1,-1), (v,1))
                                 for x, y, c in ((w,1,1), (1,w,-1))])
            for pat in patterns:
                for s,t in product(units,repeat=2):
                    raw = {}
                    for i,j,c in pat:
                        key = self.red(i*s), self.red(j*t)
                        axpy(raw, {key: c})
                    if not raw or any(1 in (g,h,self.red(g*h)) for g,h in raw):
                        continue
                    d = {self.convert(g,h): c for (g,h), c in raw.items()}
                    assert 0 < len(d) <= 8 and not self.margins(d, True)
                    yield d

    def rectangles(self, labels):
        for r, s in combinations(labels, 2):
            for c, d in combinations([u for u in labels if u not in (r,s)], 2):
                v = {self.key(r,c): 1, self.key(s,c): -1,
                     self.key(s,d): 1, self.key(r,d): -1}
                assert len(v) == 4 and not self.margins(v, False)
                yield v

    def margins(self, v, triple):
        out = {}
        for (a,b), c in v.items():
            r, s = self.coordinates(a,b)
            axpy(out, {(0,r): c, (1,s): c})
            if triple:
                axpy(out, {(2,a): c})
        return out

    def equation(self, i, j, a, b):
        assert i < j
        r, s = self.coordinates(a,b)
        assert self.key(r, s) == (a,b)
        ori = {(0,i,j,r):1, (1,i,j,s):1, (2,i,a):1, (2,j,b):-1}
        # Total row array of the skew lift. Its vanishing follows from
        # odd inversion with the two anchors fixed.
        ori[3,a,b] = 1
        ori[3,b,a] = -1
        return ori


def cell(i, j, v):
    assert i != j
    return {(i,j,a,b) if i < j else (j,i,b,a): c if i < j else -c
            for (a,b), c in v.items()}


def patterns(indices, rect, trade):
    for i,j,k,l in permutations(indices,4):
        for v in rect:
            yield {**cell(i,j,v), **cell(l,i,{(b,a): c for (a,b),c in v.items()}),
                   **cell(j,k,{(b,a): c for (a,b),c in v.items()}), **cell(k,l,v)}
    for i,j,k in permutations(indices,3):
        for v in trade:
            yield {**cell(i,j,v), **cell(j,k,{(b,a): c for (a,b),c in v.items()})}


def finite(n, p, engine=None):
    f = Labels(p)
    labels = range(2,p)
    pts = range(n)
    pairs = list(permutations(labels,2))
    rect = independent(f.rectangles(labels))
    trades = independent(f.trades(range(1,p)))
    for triples, basis in ((False,rect), (True,trades)):
        cols = [f.margins({k:1}, triples) for k in pairs]
        assert len(basis) == len(pairs) - len(independent(cols))
    eq = {(i,j,a,b): f.equation(i,j,a,b)
          for i,j in combinations(pts,2) for a,b in pairs}
    raw = []
    max_cost = 0
    for v in patterns(pts, rect, trades):
        assert not SF["combine"](eq, v)
        max_cost = max(max_cost,len(v))
        raw.append(v)
    assert max_cost <= 16
    cols = independent(raw)
    target = len(eq)-len(independent(eq.values()))
    assert target == len(cols)
    # Reverse one sign from an otherwise valid four-position expression.
    bad = dict(cols[0])
    k = next(iter(bad))
    bad[k] *= -1
    assert SF["combine"](eq,bad)
    if engine:
        a = engine["coverage"](list(eq),cols,eq)
        assert a["wanted"] == a["covered"] == target
        assert engine["_solve"](cols,bad) is None
    return dict(p=p, positions=n, rectangles=len(rect), trades=len(trades),
                triples=len(eq), kernel=target, cost=max_cost)


def rational():
    f = Labels()
    A = next(f.rectangles((Q(-5), Q(-2), Q(3), Q(7))))
    examples = []
    for c in f.trades([Q(1), Q(2), Q(3), Q(5), Q(7)]):
        if len(c) not in [len(x) for x in examples] and len(c) in (6,8):
            examples.append(c)
        if len(examples) == 2:
            break
    assert sorted(map(len,examples)) == [6,8]
    checked = 0
    for v in patterns(range(4), [A], examples):
        assert not SF["combine"]({i: f.equation(*i) for i in v}, v)
        checked += 1
    return checked


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true")
    p.add_argument("--engine", type=Path, default=Path("../Riemann-Encabulator-2"))
    args = p.parse_args()
    print("rational patterns", rational(), flush=True)
    eng = SF["engine"](args.engine) if args.full else None
    cases = [(4,7)] + ([(6,7), (4,11)] if args.full else [])
    for n, prime in cases:
        print(finite(n,prime,eng),flush=True)
