"""Direct QQ(T) checks of individual instructions and all cut orderings on samples."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import emit,verify,repair
from fractions import Fraction as Q
import sympy
from sympy.polys.fields import field
from functools import cache
from math import prod
from collections import Counter
from itertools import islice,combinations
R,T=field("T",sympy.QQ)
O=R(1)
def K(q):return R(q.numerator)/R(q.denominator)
def point(x):return (O,R(0)) if x is None else (K(x),O)
def line(a,b):return tuple((1-T)*x+T*y for x,y in zip(point(a),point(b)))
def det(x,y):return x[0]*y[1]-x[1]*y[0]
def norm(t):
    x,y,z,*r=t
    return tuple(det(p,y)*det(z,x)/(det(p,x)*det(z,y)) for p in r)
@cache
def bar(x):
    return R(x.numer.compose(T.numer,(1-T).numer))/R(x.denom.compose(T.numer,(1-T).numer))
def ep(x,i=1):return x.numer.evaluate(T.numer,i)/x.denom.evaluate(T.numer,i)
def eps(x):return x/bar(x)
@cache
def L(q):return eps(1-T+T*K(q))
def di(w):return w[0]*prod((L(t)**j for t,j in zip(verify.DIO.values(),w[1:])),start=O)
def mono(w):return ((-1)**w[0])*prod((L(t)**j for t,j in w[1]),start=O)
def paths(kind,data):
    if kind=='line':return tuple(line(a,b) for a,b in zip(*data))
    s,t=map(di,data)
    x=s*(1-t)/(s-t)
    assert eps(x)==s and eps(1-x)==t
    return tuple(point(t) for t in emit.BR)+((x,O),(bar(x),O))
def sextet(row):
    kind,m,data,h,c=row
    if kind!='repair':
        p=paths(kind,data)
        u,v=norm(tuple(p[i] for i in h))
        a,c0,b,d,g=map(eps,(u,1-v,1-u,v,u-v))
        x=(a,c0,a*c0*b/g,a*c0*d/g,b*d/g,b*d);k=a*c0*b*d/g
    else:
        z,a,b,s=data
        z,a,b,s=mono(z),mono(a),mono(b),L(s)
        k=s*(1+z-1/a-1/b+(1-z*a*b)*s)/((1+1/z-a-b)*s+1-1/(z*a*b))
        x=(z,O,a*k,b*k,s,k/(z*a*b*s))
    x=tuple(x[i] for i in c)
    assert prod(x)==k**3 and sum(x)==k*sum(1/t for t in x)
    assert all(t*bar(t)==1 for t in x+(k,))
    assert all(ep(a*b/k)!=1 for a,b in combinations(x,2))
    return x,k
def plus(z,f,n):
    if f!=1/f:
        if str(f)>str(1/f):f,n=1/f,-n
        z[f]+=n
def gamma(x,k,split=False):
    z=Counter()
    for i,j in combinations(range(6),2):
        if not split or i<3<=j:plus(z,x[i]*x[j]/k,1)
    return verify.clean(z)
def check_gamma(row):
    kind,m,data,h,c=row
    p=paths(kind,data)
    z=Counter()
    for i in range(5):
        (u,)=norm(verify.omit(p,i))
        a,b=eps(u),eps(1-u)
        for t,n in [(b,1),(a,-1),(b/a,-1)]:plus(z,t,n*(-1)**i*verify.sign(h))
    assert gamma(*sextet(row))==verify.clean(z)
    return row
def sample():
    p=next(iter(emit.body(verify.HOME/'raw.dat.gz')))
    check_gamma(next(emit.instructions()))
    check_gamma(next(row for row in emit.instructions() if row[0]=='swap'))
    z=Counter()
    for row in emit.expand_terms([p],True):
        check_gamma(row);z.update(gamma(*sextet(row),True))
    assert verify.clean(z)=={u:6*n for u,n in gamma(*sextet(row)).items()}
    print("QQ(T) affine, transposition, raw lift, all ten cuts and pointwise faces passed",flush=True)
    # Use a short auxiliary to keep the literal rational evaluation small.
    data=min(repair.short_repair(),key=lambda d:sum(map(repair.degree,d[:3])))
    R0=Counter();N=Counter();out=Counter()
    for code,n in [('135246',-1),('235146',1),('145236',1),('245136',-1)]:
        row=('repair',1,data,emit.ID,tuple(int(i)-1 for i in code))
        x,k=sextet(row)
        for t,c in gamma(x,k).items():R0[t]+=n*c
        for t,c in gamma(x,k,True).items():N[t]+=n*c
        out[tuple(ep(t) for t in x)+(ep(k),)]+=n
    h,a,b=map(mono,data[:3]);Z=Counter()
    for t,c in [(h*a,2),(a,-2),(h*b,-2),(b,2)]:plus(Z,t,c)
    assert verify.clean(N)==verify.clean(Z) and verify.clean(Z)
    assert not verify.clean(out) and not verify.clean(R0)
    print("QQ(T) four cuts, endpoints, full sum, crossed sum and signs passed",flush=True)
if __name__=="__main__":
    if not __debug__:raise SystemExit("Run without -O.")
    sample()
