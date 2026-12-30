"""Signed numerical interpolation in POINT-SUMS.md. All ranks are over Q.

    python -X utf8 -IB roadmap/sum_ranks.py --engine ../RE2-alpha11 --full

Without --full use just the two weights detecting the seventh-degree term.
The prime selects a candidate basis. Exact dimensions follow from traces,
inclusions and the Encabulator rank calculations. No floating point.
"""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, prod
from pathlib import Path
from random import Random
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")


def parity(g):
    return (-1)**sum(x > y for i, x in enumerate(g) for y in g[i+1:])


def difference(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def induced(g):
    # Six times the canonical section, then reindex, then project.
    M = ((4, -2, 0), (-2, 4, 0), (-2, -2, 0), (0, 0, 3), (0, 0, -3))
    v = [M[i] for i in g]
    return (difference(v[0], v[2]), difference(v[1], v[2]), difference(v[3], v[4]))


def stabilizer():
    for g in permutations(range(3)):
        for t in ((3, 4), (4, 3)):
            mat = induced(g+t)
            assert all(x % 6 == 0 for row in mat for x in row)
            yield parity(g+t), tuple(tuple(x//6 for x in r) for r in mat)


def transfers():
    for I in combinations(range(5), 2):
        g = tuple(x for x in range(5) if x not in I)+I
        yield parity(g), induced(tuple(g.index(i) for i in range(5)))


B = [(1, ((1, 0, -1), (0, 1, -1)))]
H, K = list(stabilizer()), list(transfers())


@lru_cache(None)
def mono(n, m):
    if n == 1:
        return ((m,),)
    return tuple((i,)+u for i in range(m+1) for u in mono(n-1, m-i))


@lru_cache(None)
def powcol(M, w):
    n = len(M)
    d = {(0,)*n: 1}
    for l, a in enumerate(w):
        for _ in range(a):
            p = defaultdict(int)
            for x, v in d.items():
                for j, row in enumerate(M):
                    if v*row[l]:
                        y = x[:j]+(x[j]+1,)+x[j+1:]
                        p[y] += v*row[l]
            d = p
    return tuple((x, v) for x, v in sorted(d.items()) if v)


def action(mats, x):
    val = defaultdict(int)
    for s, M in mats:
        for t in product(*(powcol(M, b) for b in x)):
            val[tuple(w for w, _ in t)] += s*prod(a for _, a in t)
    return {i: v for i, v in val.items() if v}


def apply(mats, v):
    y = defaultdict(int)
    for x, a in v.items():
        for i, b in action(mats, x).items():
            y[i] += a*b
    return {i: x for i, x in y.items() if x}


def select(cols, p):
    pivot = {}
    for i, c in enumerate(cols):
        w = {k: v % p for k, v in c.items() if v % p}
        while w:
            x = min(w)
            if x not in pivot:
                t = pow(w[x], -1, p)
                pivot[x] = {k: j*t % p for k, j in w.items()}
                yield i
                break
            v = w[x]
            for k, z in pivot[x].items():
                a = (w.get(k, 0)-v*z) % p
                if a:
                    w[k] = a
                else:
                    w.pop(k, None)


def normal(v):
    # Evaluate P by a mixed second derivative. The three cyclic terms
    # agree after the signed projection. Row keys disjoint from B.
    out = {}
    fst = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
    snd = ((1, -1, 0), (0, 0, 1), (1, 1, 0))

    def D(X, h, L):
        z = 0
        for a, b in enumerate(X):
            if b and h[a]:
                z += b*h[a]*prod(L[j]**(c-int(j == a)) for j, c in enumerate(X))
        return z

    for i, j in combinations(range(3), 2):
        r = 0
        for (L, h, k), c in [(fst, 4), (snd, -3)]:
            for m, coef in v.items():
                det = D(m[i], h, L)*D(m[j], k, L)-D(m[i], k, L)*D(m[j], h, L)
                norm = prod(L[a]**b for a, b in enumerate(m[3-i-j]))
                r += c*coef*det*norm
        if r:
            out[i, j] = r
    return out


def seventh(mu):
    # Polynomial dual of a single Q coordinate, including factorials.
    if mu not in [(3, 3, 1), (3, 2, 2)]:
        return {}
    det = [(parity(g), tuple(enumerate(g))) for g in permutations(range(3))]

    def minor(i, j):
        return [(1, ((i, 0), (j, 1))), (-1, ((j, 0), (i, 1)))]

    def two(i, j, a, b):
        # p3=0, encoded by an out-of-range index 3.
        return [(s, ((u, v), (w, 2))) for u, w, q in [(i, j, 1), (j, i, -1)]
                for v, s in [(a, q), (b, -q)] if v != 3]

    val = defaultdict(int)
    J = 1 if mu[1] == 3 else 2
    pairs = [(minor(0, 1), minor(0, J))]
    pairs += [(two(0, 1, a, b), two(0, J, a, b)) for a, b in [(0, 1), (1, 3), (3, 0)]]
    for f, g in pairs:
        for (s, m), (t, r), (z, u) in product(det, f, g):
            X = m+r+u
            ex = tuple(tuple(X.count((i, j)) for j in range(3)) for i in range(3))
            assert tuple(map(sum, ex)) == mu
            val[ex] += s*t*z*prod(factorial(a) for v in ex for a in v)
    return dict(val)

def double_deletion(X, p):
    q = difference(tuple(map(sum, zip(*X, strict=True))), p)
    for g in permutations(range(5)):
        i, j, k, r, l = g
        a, b = difference(p, X[i]), difference(q, X[j])
        yield parity(g), difference(a, X[k]), difference(b, X[k]), difference(X[r], X[l])


def exponents(a, m):
    return tuple((b, prod(c**i for i, c in zip(b, a, strict=True))*factorial(m)
                  // prod(factorial(i) for i in b)) for b in mono(3, m)
                 if all(u or not v for u, v in zip(a, b, strict=True)))


def polar(chain, mu):
    val = defaultdict(int)
    for s, a, b, c in chain:
        for e in product(*(exponents(t, m) for t, m in zip(zip(a, b, c), mu, strict=True))):
            val[tuple(x for x, _ in e)] += s*prod(x for _, x in e)
    return {i: x for i, x in val.items() if x}


def dd_columns(mu):
    rng = Random(5)
    for _ in range(4):
        X = [tuple(rng.randrange(-3, 4) for j in range(3)) for i in range(6)]
        v = apply(H, polar(double_deletion(X[:5], X[5]), mu))
        assert not apply(B, v)
        yield v


def test(mu, rank):
    mons = list(product(*(mono(3, m) for m in mu)))
    proj = [action(H, x) for x in mons]
    dim, rem = divmod(sum(c.get(x, 0) for x, c in zip(mons, proj, strict=True)), 12)
    assert rem == 0
    data = [proj[i] for i in select(proj, 1009)]
    assert len(data) == dim
    im = [apply(K, c) for c in data]
    Q = seventh(mu)

    def detectors(v):
        q = sum(Q.get(i, 0)*x for i, x in v.items())
        return apply(B, v) | normal(v) | ({(7,): q} if q else {})

    assert all(not detectors(c) for c in im)
    A = rank(im)
    D = rank([apply(B, c) for c in data])
    R = rank([apply(B, c) | normal(c) for c in data])
    F = rank([detectors(c) for c in data])
    assert A+F == dim
    assert F-R == int(bool(Q))
    gap = dim-A-D
    if sum(mu) == 7:
        assert rank(im+list(dd_columns(mu)))+D == dim
    if sum(mu) in [3, 5]:
        assert gap == int(min(mu) > 0)
    if mu == (3, 2, 2):
        bad = [(-K[0][0], K[0][1]), *K[1:]]
        assert any(detectors(apply(bad, c)) for c in data)
        print("wrong transfer sign rejected")
    print(mu, "dim", dim, "K", A, "B", D, "P adds", R-D, "Q adds", F-R, flush=True)
    return dim, A, D, R-D, F-R


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--full", action="store_true")
    arg.add_argument("--engine", type=Path, default=Path("../RE2-alpha11"))
    opt = arg.parse_args()
    engine = runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))["engine"]
    rank = engine(opt.engine)["rank"]
    out = [test(mu, rank) for d in range(1, 10, 2) for mu in mono(3, d)
           if mu[0] >= mu[1] >= mu[2] and (opt.full or mu in [(3, 2, 2), (3, 3, 1)])]
    print("ok weights", len(out), "totals", list(map(sum, zip(*out, strict=True))))
