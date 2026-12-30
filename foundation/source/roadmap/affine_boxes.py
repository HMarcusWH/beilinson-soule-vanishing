"""Check AFFINE-BOXES.md over rational functions and finite fields.

python -X utf8 -IB roadmap/affine_boxes.py
python -X utf8 -IB roadmap/affine_boxes.py --full --engine ../Riemann-Encabulator-2

The finite ranks test only the scalar system. Geometric test data are
chosen independently on the curve y^2 = x^3 - x over F_1000003.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
from random import Random
import runpy

import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions")


def formulas():
    m, n, w, a = sp.symbols("m n w a")
    d = 1-a
    T = lambda r: 1/(a*r)
    D = lambda r: -(r+1)/(a*r+1)
    eq = lambda x, y: sp.cancel(x-y) == 0
    assert eq(D(T(m)), T(D(m))) and eq(D(D(m)), m) and eq(T(T(m)), m)
    g, h = w/(w-m), (w+1)/(w-m)
    s = (w-m)/(w-n)
    H, G = 1+(g-1)*(1+a*n), 1+(h-1)*(1+a*n)/d
    u0, u1, u2, u3 = (w, w/(a*m*n), -1-d*(w+1)/(a*(m+1)*(n+1)),
                     (-d*w-1-a*(m+n+m*n))/((a*m+1)*(a*n+1)))
    rows = [(h,g,m,n,u0), (H,g,T(n),T(m),u1), (h,G,D(T(n)),D(T(m)),u2),
            (H,G,D(m),D(n),u3)]
    for b, c, l, r, u in rows:
        assert eq((c-1)/(b-c), l)
        assert eq((s*c-1)/(s*b-s*c), r)
        assert eq(c/(b-c), u)

    x,y,v,t,z,b = sp.symbols("x y v t z b")
    vs = [(0,1), (1,0), (1,-1), (-a,1)]
    ls = [(0,0), (0,0), (-1,0), (0,-a)]
    dot = lambda p, q: p[0]*q[0]+p[1]*q[1]
    comm = lambda i,j: sp.expand(dot(ls[j],vs[i])-dot(ls[i],vs[j]))
    assert [comm(i,j) for i in range(4) for j in range(i+1,4)] == [0,0,-a,-1,0,0]
    for i, (_, _, l, r, u) in enumerate(rows):
        arg = u.subs({m:y/x, n:t/v, w:z/(x*v)})
        ch = {v:v+b*vs[i][0], t:t+b*vs[i][1], z:z+b*dot(ls[i],(x,y))}
        assert eq(arg, arg.subs(ch, simultaneous=True))
        assert eq(arg, arg.subs({x:v, y:t, v:x, t:y}, simultaneous=True))
    # Ordinary reciprocal labels at x, i, j in the homogenization.
    A, B, C = z/v-y, z/v+x, z/v
    values = {m:y/x, n:t/v, w:z/(x*v)}
    assert eq(h.subs(values), B/A) and eq(g.subs(values), C/A)
    assert eq((1/s).subs(values)*A, C-t/v*(B-C))
    for j in range(3):
        data = {x:x+b*vs[j][0], y:y+b*vs[j][1], z:z+b*dot(ls[j],(v,t))}
        for l,entry in enumerate([A,B,C]):
            assert eq(entry.subs(data, simultaneous=True)-entry,
                      [(-b,0,0),(0,b,0),(0,0,-b)][j][l])
    return len(rows)


def curve(examples):
    P, O = 1000003, None
    assert sp.isprime(P) and P%4 == 3
    inv = lambda x: pow(x, -1, P)
    def neg(A):
        return None if A is None else (A[0], -A[1]%P)
    def add(A, B):
        if A is None:
            return B
        if B is None:
            return A
        if A == neg(B):
            return O
        x,y = A
        u,v = B
        h = ((3*x*x-1)*inv(2*y) if A == B else (y-v)*inv(x-u))%P
        z = (h*h-x-u)%P
        return z, (h*(x-z)-y)%P
    sub = lambda a,b: add(a,neg(b))

    def F(p,y):
        assert y != O and y != p
        if p == O:
            return y[0]
        if neg(p) == y:
            return ((3*y[0]**2-1)*inv(2*y[1]))%P
        return ((y[1]+p[1])*inv(y[0]-p[0]))%P

    pts = []
    for x in range(2, P):
        r = (x*x*x-x)%P
        if r and pow(r,(P-1)//2,P) == 1:
            pts.append((x,pow(r,(P+1)//4,P)))
        if len(pts) == 600:
            break

    rng = Random(87)
    for it in range(examples):
        x,i,j,p,q = rng.sample(pts,5)
        if it%2 == 0:
            x = (0,0)
        x2 = add(x,x)
        R = lambda p,z: (F(p,z)-F(p,x))%P
        ratio = lambda p: R(p,i)*inv(R(p,j))%P
        r,t,d = map(ratio,(p,q,x2))
        assert len({0,1,r,t,d}) == 5
        g = 72
        h = (1+(g-1)*r)%P
        s = (t-1)*inv(t*g-h)%P
        H = (1+(g-1)*(t-d)*inv(t-1))%P
        G = (1+(h-1)*(t-d)*inv(d*(t-1)))%P
        k = sub(add(p,q),add(i,j))
        b = (1+(g-1)*R(p,k)*inv(R(p,j)))%P
        I,J = sub(x2,i),sub(x2,j)
        assert len({O,x,i,j,I,J,k}) == 7
        for y,z,U,V,pp,qq in [
                (i,j,h,g,p,q),
                (I,j,H,g,sub(add(x,q),i),sub(add(x,p),i)),
                (i,J,h,G,sub(add(x,q),j),sub(add(x,p),j)),
                (I,J,H,G,sub(add(x2,p),add(i,j)),sub(add(x2,q),add(i,j)))]:
            for pole, scale in [(pp,1),(qq,s)]:
                assert len({0,1,scale*b%P,scale*U%P,scale*V%P}) == 5
                L = (scale*b-1)*inv(R(pole,k))%P
                assert (1+L*R(pole,y)-scale*U)%P == 0
                assert (1+L*R(pole,z)-scale*V)%P == 0
    return examples

def finite(p,d,checker):
    K = range(1,p-1)
    T = lambda m: pow((1-d)*m, -1, p)
    D = lambda m: -(m+1)*pow((1-d)*m+1, -1, p)%p
    rows = [m for m in K if ((1-d)*m+1)%p]
    keys = [(j,m,w) for j in (0,1) for m in rows for w in K if m!=w]
    eq = {k:{} for k in keys}
    count = 0
    for m,n in combinations(rows,2):
        for u in range(2,p):
            line = Counter()
            for j,y,z,v in [(0,m,n,1), (0,D(m),D(n),-1),
                            (1,T(n),T(m),1), (1,D(T(n)),D(T(m)),-1)]:
                w = ((1-u)*y+u*z)%p
                if w not in K:
                    break
                line[j,y,w] += v
                line[j,z,w] -= v
            else:
                for k,v in line.items():
                    if v:
                        eq[k][count] = v
                count += 1
    # Candidate solutions. The row functions P and Q have difference
    # P(m)-Q(T(m)) invariant under D. The two vertex functions occur
    # with a sign change for the inverted second position.
    cols = {}
    for key in keys:
        j,m,w = key
        H,G = (w+1)*pow(w-m,-1,p)%p, w*pow(w-m,-1,p)%p
        b = T(m) if j==1 else m
        spec = [(("h",H),1), (("g",G),2*j-1), (("c",j,w),1), (("r",b),1)]
        if j==1:
            spec.append((("b",min(b,D(b))),1))
        for index,co in spec:
            cols.setdefault(index,{})[key]=co
    r = checker["coverage"](keys,list(cols.values()),eq)
    return (p,d,count,len(keys),r["rank_W"],r["rank_A"],r["missing"])


if __name__ == "__main__":
    opts = ArgumentParser(description=__doc__)
    opts.add_argument("--full", action="store_true")
    opts.add_argument("--engine", type=Path, default=Path("../Riemann-Encabulator-2"))
    args = opts.parse_args()
    print("symbolic rows", formulas(), flush=True)
    print("elliptic configurations", curve(220 if args.full else 12), flush=True)
    if args.full:
        f = runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))
        re2 = f["engine"](args.engine)
        for p,gaps in [(11,(9,12,8)),(13,(0,0,0)),(17,(0,0,0))]:
            for d,gap in zip((2,4,p-1),gaps,strict=True):
                data = finite(p,d,re2)
                print("p,d,equations,coordinates,constraints,potentials,gap",data,flush=True)
                assert data[-1] == gap
