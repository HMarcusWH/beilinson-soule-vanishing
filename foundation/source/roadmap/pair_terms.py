"""Trace identity and equal-label specializations for PAIR-TERMS.md.

python -X utf8 -IB roadmap/pair_terms.py
python -X utf8 -IB roadmap/pair_terms.py --full

Use actual poles and values on y^2=x^3-x over F_1031. Only split fibres
of degree four are used for the trace. All regular p are tested for the
involution and the transfer parameters, including the beta=1 case.
"""
from argparse import ArgumentParser
from collections import defaultdict
from random import Random

if not __debug__:
    raise RuntimeError("Enable assertions")


def run(examples):
    P, O = 1031, None
    inv = lambda x: pow(x,-1,P)
    neg = lambda A: O if A is O else (A[0],-A[1]%P)
    def add(A,B):
        if A is O:
            return B
        if B is O:
            return A
        if A==neg(B):
            return O
        x,y = A
        u,v = B
        m = (3*x*x-1)*inv(2*y)%P if A==B else (v-y)*inv(u-x)%P
        r = (m*m-x-u)%P
        return r,(m*(x-r)-y)%P
    sub = lambda a,b:add(a,neg(b))

    def F(p,z):
        if z==O or p==z:
            raise ValueError("pole")
        if p==O:
            return z[0]
        if neg(p)==z:
            return (3*z[0]**2-1)*inv(2*z[1])%P
        return (z[1]+p[1])*inv(z[0]-p[0])%P

    x = (0,0)
    G = lambda p,z:(F(p,z)-F(p,x))%P
    pts = []
    for u in range(P):
        y = pow((u**3-u)%P,(P+1)//4,P)
        if (y*y-u**3+u)%P==0:
            pts.append((u,y))
            if y:
                pts.append((u,-y%P))
    assert len(pts)==1031 and add(x,x)==O
    rng = Random(87)
    tested = split = special = 0
    for _ in range(examples):
        i,j,k = rng.sample([pt for pt in pts if pt[1]],3)
        S = add(add(i,j),k)
        R = lambda p:G(p,i)*inv(G(p,j))%P
        d = R(O)
        assert d not in (0,1)
        L = ((d-1)*(inv(R(neg(k))-1)+inv(R(k)-1)) + 2
             -R(add(j,k))-R(add(x,add(i,k))))%P
        assert L
        vals = defaultdict(list)
        for p in pts:
            q = sub(S,p)
            try:
                a,b,e = (G(p,z) for z in [i,j,k])
                A,B,E = (G(q,z) for z in [i,j,k])
                r = a*(B-A)*inv(A*(b-a))%P
                h = (b*A-a*B)*inv(A-B)%P
                u = add(x,sub(q,i))
                gamma = G(u,neg(i))*e*inv(G(u,k))%P
                beta = gamma*inv(a)%P
                rp,rq = R(p),R(q)
                j1 = (1-(rq-d)*inv((rq-1)*rp))%P
                j2 = (1-(rp-d)*inv((rp-1)*rq))%P
                slope = (b-a)*inv(B-A)%P
                slope2 = G(u,j)*inv(G(u,k))%P
                slope3 = (gamma-h)*inv(a-h)%P
            except ValueError:
                continue
            if r in (0,1) or len({0,h,a,b,e})<5 or gamma in (0,h,b,e):
                continue
            assert a==r*(a-h)%P and (e-h)%P==slope*E%P
            assert b==e*slope2%P and j1==(1-beta)%P and j2==r*j1%P
            assert (1-slope3)%P==r*j1%P
            tested += 1
            if j1==0:
                assert a==gamma and slope3==1
                special += 1
            vals[r].append(j1)
        for r,v in vals.items():
            assert len(v)<=4
            if len(v)==4:
                assert sum(v)%P==L*(1+inv(r))%P
                split += 1
    assert split and tested
    return tested,split,special


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--full",action="store_true")
    print("regular instances, split degree-four fibres, beta=1",run(14 if p.parse_args().full else 2))
