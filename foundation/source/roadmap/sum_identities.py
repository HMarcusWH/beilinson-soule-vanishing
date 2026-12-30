"""Universal integer identities for POINT-SUMS.md and COMPANION-DEFECT.md.

    python -X utf8 -IB roadmap/sum_identities.py --engine ../RE2-alpha11

Rebuild the four-direction cases, the two detectors on formal labels, the
double-deletion and affine square identities and the orbit moments.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod
from pathlib import Path
import runpy
import sys

from flint import fmpz_mat

if not __debug__:
    raise RuntimeError("Enable assertions")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import elliptic_peak as peak


def add(*x):
    return tuple(map(sum, zip(*x, strict=True)))


def mul(v, c=-1):
    return tuple(c*i for i in v)


def sub(u, v):
    return add(u, mul(v))


def unit(n):
    return [tuple(int(i == j) for j in range(n)) for i in range(n)]


def det(a, b):
    return tuple(a[i]*b[j]-b[i]*a[j] for i, j in combinations(range(len(a)), 2))


def det3(a, b, c):
    return tuple(sum((u[i]*v[j]-v[i]*u[j])*w[k] for u, v, w in [(a, b, c), (b, c, a), (c, a, b)])
                 for i, j, k in combinations(range(len(a)), 3))


def parity(g):
    return (-1)**sum(x > y for i, x in enumerate(g) for y in g[i+1:])


def frames():
    e = unit(4)+[(-1,)*4]
    edges = list(combinations(range(5), 2))
    directions = {ij: add(*(e[i] for i in ij)) for ij in edges}

    def mat(I):
        return fmpz_mat([directions[i] for i in I])

    assert all(mat(I).rank() == 3 for I in combinations(edges, 3))
    assert all(mat(I).rank() == 4 for I in combinations(edges, 5))
    determinants, deg = Counter(), Counter()
    for I in combinations(edges, 4):
        d = abs(int(mat(I).det()))
        determinants[d] += 1
        if d == 0:
            deg[tuple(sorted(sum(i in a for a in I) for i in range(5)))] += 1
    assert deg == {(0, 2, 2, 2, 2): 15, (1, 1, 2, 2, 2): 10}
    assert max(determinants) <= 3
    print("determinants", sorted(determinants.items()), "circuits", sorted(deg.items()))


def put(P, a, t, d):
    if any(t):
        k = 1 if t > mul(t) else -1
        for i, x in enumerate(d):
            if x:
                P[mul(t, k), i] += a*k*x


def periods(chain):
    P, Q = Counter(), Counter()
    for s, a, b, c, t in chain:
        A = det(sub(a, c), sub(b, c))
        D = det3(sub(a, c), sub(b, c), t)
        put(P, 4*s, t, A)
        for u, v, w in [(a, b, c), (b, c, a), (c, a, b)]:
            put(P, -s, sub(u, v), det(t, sub(add(u, v), mul(w, 2))))
        for y in [A]+[det(t, sub(u, v)) for u, v in [(a, b), (b, c), (c, a)]]:
            Y = [(j, r) for j, r in enumerate(y) if r]
            for i, x in enumerate(D):
                if x:
                    for j, r in Y:
                        for k, z in Y:
                            Q[i, j, k] += s*x*r*z
    return P, Q


def five():
    X = unit(5)
    for g in permutations(range(5)):
        i, j, k, r, l = g
        yield parity(g), X[i], X[j], X[k], sub(X[r], X[l])


def dd(X, p):
    q = sub(add(*X), p)
    for g in permutations(range(5)):
        i, j, k, r, l = g
        yield parity(g), sub(p, X[i]), sub(q, X[j]), X[k], sub(X[r], X[l])


def double():
    X = unit(6)
    p = X.pop()
    z = sub(mul(p, 2), add(*X))
    P, Q = periods(dd(X, p))
    R = Counter()
    for i, j in combinations(range(5), 2):
        u, v, w = [X[a] for a in range(5) if a not in (i, j)]
        A, t = det(sub(u, w), sub(v, w)), sub(X[i], X[j])
        for a, l in [(1, add(t, z)), (1, sub(t, z)), (-2, t)]:
            put(R, 8*a*(-1)**(i+j-1), l, A)
    assert P == R and any(Q.values())
    Y = [mul(x, 2) for x in unit(5)]
    assert not any(periods(dd(Y, add(*unit(5))))[1].values())
    print("double deletion", len({t for (t, _), v in P.items() if v}),
          "labels and", sum(bool(x) for x in Q.values()), "nonzero tensor entries")


def square(x, i, j, p, q):
    V = {}
    k = sub(add(p, q), add(i, j))
    for B in product(range(2), repeat=2):
        a = [i, j, k]
        r, s = p, q
        for m in range(2):
            if B[m]:
                z = add(x, a[(m+1) % 3], a[(m+2) % 3])
                r, s = sub(z, r), sub(z, s)
                a[m] = sub(mul(x, 2), a[m])
        V[B] = (a, r, s)

    def tri(sign, u, v, X):
        assert add(u, v) == add(*X)
        for h in range(3):
            a, b, d = X[h:]+X[:h]
            yield sign, u, v, b, sub(a, d)

    for B, (a, r, s) in V.items():
        c = (-1)**sum(B)
        yield from tri(c, r, s, a)
        for m in range(2):
            if not B[m]:
                _, r1, s1 = V[B[:m]+(1,)+B[m+1:]]
                t = [x, a[(m+1) % 3], a[(m+2) % 3]]
                yield from tri(c, s, s1, t)
                yield from tri(-c, r, r1, t)


def transfers():
    x, i, j, p, q, t = unit(6)
    for u, v in [(p, q), (q, t), (t, p)]:
        yield from square(x, i, j, u, v)


def signs():
    for name, f in [("pentad", five), ("square", transfers)]:
        chain = list(f())
        assert all(not any(r.values()) for r in periods(chain))
        chain[0] = (-chain[0][0], *chain[0][1:])
        assert all(any(r.values()) for r in periods(chain))
        print(name, len(chain), "terms, both identities pass and wrong sign rejected")

def orbit():
    _, index, boundary = peak.coordinates(peak.orbit())
    data = {}
    for (q, x), (j, s) in index.items():
        m = sum(q[0], peak.ZERO)
        z = sum(x, peak.ZERO)-m
        a, b, c = [m-y for y in x]
        rows = Counter()
        for u, v, w in [(a, b, c), (b, c, a), (c, a, b)]:
            put(rows, -s, u-v, det(z, u+v-w-w))
        put(rows, 4*s, z, det(a-c, b-c))
        W = mul(det3(a-c, b-c, z), s)
        assert data.setdefault(j, (rows, W)) == (rows, W)
    ids = sorted({x for rows, _ in data.values() for x, i in rows})
    assert len(data) == 540 and len(ids) == 63
    return ids, data, boundary


def moments(rank):
    ids, data, boundary = orbit()
    D = [data[j][1] for j in range(540)]
    M = fmpz_mat(D)
    assert (fmpz_mat(peak.inputs()[0][:1080]+boundary)*M).is_zero()
    W = M.transpose()*M
    assert rank([dict(enumerate(map(int, t))) for t in W.tolist()]) == W.rank() == 20
    print("orbit", len(ids), "labels, 1120 rows zero, volume rank", W.rank())
    H = fmpz_mat([[data[j][0][x, i] for j in range(540)] for x in ids for i in range(15)])*M
    L = fmpz_mat([[int(H[15*k+i, r]) for i in range(15) for r in range(20)]
                  for k in range(len(ids))])

    def coeff(m, wd, t):
        if not set(wd) < set(t):
            return 0
        e, = set(t)-set(wd)
        if e not in m:
            return 0
        q = list(m)
        q.remove(e)
        return (-1)**t.index(e)*(1 if not q else (2 if q[0]//2 == q[1]//2 else 0))

    for d, a, b in [(1, 10, 3), (3, 2, 1)]:
        mons = list(combinations_with_replacement(range(6), d))
        E = fmpz_mat([[prod(x[j] for j in i)*factorial(d)
                       // prod(factorial(i.count(t)) for t in range(6))
                       for x in ids] for i in mons])
        P = E*L
        act = fmpz_mat([[coeff(m, wd, t) for t in combinations(range(6), 3)]
                        for m in mons for wd in combinations(range(6), 2)])*W
        assert (b*P).entries() == (a*act).entries()
        print("degree", d+2, "moment equalities", len(P.entries()), "factor", a, "/", b)


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--engine", type=Path, default=Path("../RE2-alpha11"))
    opt = arg.parse_args()
    engine = runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))["engine"]
    frames()
    signs()
    double()
    moments(engine(opt.engine)["rank"])
