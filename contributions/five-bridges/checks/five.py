"""Re-use three involutions for the determinant sign. Adapted from
the construction in Fifty-six.zip/programs.py, with a different choice
of slots, scalings, and translation subroutines. Run from the packet root.
"""
import json,sys
from pathlib import Path
from math import lcm,isqrt
from fractions import Fraction as Q
from functools import cache
from unittest.mock import patch
from shorten import pg,old,new,prune
ORDER=[53,11,42,47,12]

def compile5():
    K=[pg.chronological(pg.G,pg.initial['words'][j][:2]) for j in ORDER]
    x,y,v=pg.bez(224639,79046);assert v==1
    A=pg.canon(224639,-y,79046,x)
    pre=[A if j in (42,47,53) else pg.one for j in ORDER]
    C=[pg.conj(pg.inv(a),g) for a,g in zip(pre,K)]
    R=[Q(-pg.det(g),g[2]**2) for g in C]
    N=lcm(*pg.P,*(pg.norm(r) for r in R),abs((1-R[2]/R[3]).numerator))
    with patch.object(pg,'K',C),patch.object(pg,'multiplier',old):
        b,u,l,h=pg.old_book(N)
        q=[]
        # Euclidean left reduction in SL2(Z) for the common chart.
        m,n,v,r=A
        w=b.one
        while v:
            a=m//v
            m,n,v,r=-v,-r,m-a*v,n-a*r
            w=b.times(u(-1),l(1),u(-1),u(-a),w)
        shift=b.verified(b.times(b.inv(w),u(Q(n,m))),A)
        for i,g in enumerate(C):
            t=N if i==0 else 1
            off=int(i in (2,3))
            q.append(b.times(shift if pre[i]==A else b.one,u(Q(g[0],g[2])),h(Q(1,t)),u(-off)))
            R[i]*=t**4
    k=[pg.conj(pg.inv(b.M[o]),g) for o,g in zip(q,K)]
    assert all(v==pg.conj(pg.U(int(i in (2,3))),pg.fl(R[i])) for i,v in enumerate(k))
    print('five slots',ORDER,'N bits',N.bit_length())
    c=json.loads(Path('changes.json').read_bytes())
    # Record denominators once, then use a shared translation.
    denoms=[]
    def build(M=None):
        a=pg.Book(k)
        t=a.times(a.let(1),a.let(2));lam=R[0]/R[1]
        if M is not None:make=new(a,None,[(t,lam)],M)
        @cache
        def upper(x):
            if M is None:
                denoms.append(Q(x).denominator)
                return a.one
            return a.verified(make(x),pg.U(x))
        def lower(x):return a.conjugate(a.let(1),upper(R[0]*x))
        def weyl(t):
            t=Q(t)
            return a.times(upper(t),lower(-1/t),upper(t))
        def torus(t):return a.times(weyl(t),weyl(-1))
        def special(g):
            m,n,p,r=g;w=a.one
            while p:
                z=m//p
                m,n,p,r=-p,-r,m-z*p,n-z*r
                w=a.times(weyl(-1),upper(-z),w)
            t=isqrt(m*r);assert t*t==m*r and t
            out=a.times(a.inv(w),torus(Q(m,t)),upper(Q(n,m)))
            if M is not None:a.verified(out,g)
            return out
        # The three letters at positions 1,3,4 also supply the sign.
        j=a.times(a.let(1),a.let(3),a.let(4))
        ref=a.times(special(pg.mul(pg.diag(-1),pg.inv(a.M[j]))),j)
        if M is not None:a.verified(ref,pg.diag(-1))
        def spell(v):
            if v[0]=='s':return special(pg.G[v[1]-1])
            if v[0]=='n':return ref
            if v[0]=='d':return torus(2)
            assert v[0] in ('u','l')
            return (upper if v[0]=='u' else lower)(Q(v[1]))
        roots=[spell(v) for v in c['names']]
        return dict(order=ORDER,old=b.ops,conjugators=q,new=a.ops,spelling=roots)
    build()
    p=build(lcm(*denoms))
    prune(p,'old','conjugators');prune(p,'new','spelling')
    print('used nodes',len(p['old']),len(p['new']))
    return p
if __name__=='__main__':
    out=Path(sys.argv[1]) if len(sys.argv)>1 else Path('five.json')
    assert out.resolve()!=Path('programs.json').resolve()
    p=compile5();raw=json.dumps(p,separators=(',',':'),sort_keys=True).encode()
    if out.exists():assert out.read_bytes()==raw
    else:out.write_bytes(raw)
