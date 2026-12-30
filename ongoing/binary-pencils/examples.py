"""Check the three pencils in the split test with rational linear algebra.
Run with python -IB examples.py. No packages are required.
"""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def mat(m, n, arrows):
    a = [[0] * n for _ in range(m)]
    for i, j in arrows:
        a[i][j] += 1
    return a


def mul(a, b):
    assert len(a[0]) == len(b)
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def mix(a, b, t):
    return [[(1-t)*x + t*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Q, row))
        for i in range(len(v)):
            if not v[i]:
                continue
            if i in basis:
                v = [x-v[i]*y for x, y in zip(v, basis[i])]
            else:
                basis[i] = [x/v[i] for x in v]
                break
    return len(basis)


def conditions(src, dst, left=None, right=None):
    """Rank of the intertwiner equation with optional zero composite."""
    def flat(a):
        return [s for u in a for s in u]
    rows = []
    m, n = len(dst), len(src)
    for i, j in product(range(m), range(n)):
        f = mat(m, n, [(i, j)])
        row = [x-y for x, y in zip(flat(mul(dst, f)), flat(mul(f, src)))]
        if left is not None:
            row += flat(mul(left, f))
        if right is not None:
            row += flat(mul(f, right))
        rows.append(row)
    return rank(rows)


def run():
    # A and C both have basis e, te, h. B has basis e0, e1, e2, f0, f1, g.
    A = mat(3, 3, [(1,0)])
    B = mat(6, 6, [(1,0),(2,1),(4,3)])
    a0 = mat(6, 3, [(1,0),(2,1),(5,2)])
    a1 = mat(6, 3, [(3,0),(4,1),(2,2)])
    b0 = mat(3, 6, [(2,0),(0,3),(1,4)])
    b1 = mat(3, 6, [(0,0),(1,1),(2,5)])
    # In the third pencil the basis of the source is A followed by C.
    shared = [(1,0),(4,3)]
    d0 = mat(6, 6, shared + [(0,5)])
    d1 = mat(6, 6, shared + [(2,4)])
    for a, b, d, complement in [(a0,b0,d0,[3,4,0]), (a1,b1,d1,[0,1,5])]:
        assert mul(B,a) == mul(a,A) and mul(b,B) == mul(A,b)
        assert mul(b,a) == mat(3,3,[]) and rank(a) == rank(b) == 3
        S = [v + w for v, w in zip(a, mat(6,3,[(i,j) for j,i in enumerate(complement)]))]
        assert rank(S) == 6 and mul(S,d) == mul(B,S)
        assert mul(b,S) == mat(3,6,[(i,3+i) for i in range(3)])
    for t in map(Q, ['0','1','1/2','2','-1']):
        a, b, d = mix(a0,a1,t), mix(b0,b1,t), mix(d0,d1,t)
        assert rank(a) == rank(b) == 3
        ranks = (conditions(B,A,right=a)-conditions(B,A),
                 conditions(A,B,left=b)-conditions(A,B),
                 conditions(d,B))
        shape = (rank(d),rank(mul(d,d)),rank(mul(mul(d,d),d)))
        assert ranks == ((3,3,22) if t in (0,1) else (5,5,24))
        assert shape == ((3,1,0) if t in (0,1) else (4,2,0))
        print("parameter", t, "pencil ranks", *ranks, "ranks of powers", *shape)
    print("PASS exact sequences, splittings and three rank jumps")


if __name__ == "__main__":
    run()
