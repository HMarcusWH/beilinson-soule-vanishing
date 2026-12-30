"""Decode a macro from split.solution() to explicit Q(T) sextuples using SymPy.
Each output is (coefficient, six entries in order, K). This is intended for
inspection and independent small-case checks. Do not retain the full stream.
"""
import split as s
from sympy.polys.fields import field
from sympy import QQ
from itertools import combinations
F,T=field("T",QQ)
one=F.one
def at(w,t):
    def val(p):return sum((one*coeff*(t**n if n else one) for (n,),coeff in p.items()),F.zero)
    return val(w.numer)/val(w.denom)
def bar(w):return at(w,1-T)
def eps(w):return w/bar(w)
def scalar(q):return one*q.numerator/q.denominator
def hom(a,b):
    num,den=s.path(a,b)
    return tuple(scalar(u)+T*scalar(v) for u,v in (num,den))
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def cr(a,b,c,d):return det(d,b)*det(c,a)/(det(d,a)*det(c,b))
def word(w):
    sign,ex=w
    r=(-1)**sign*one
    for v,n in ex:r*=eps(1-T+scalar(v)*T)**n
    return r
def pentad(u,v):
    a,c,b,d,g=map(eps,(u,1-v,1-u,v,u-v))
    return (a,c,a*c*b/g,a*c*d/g,b*d/g,b*d),a*c*b*d/g
def plain(kind,x,y):
    if kind=='pentad':
        a,b,c,d,e=map(lambda z:hom(*z),zip(x,y))
        return pentad(cr(a,b,c,d),cr(a,b,c,e))
    assert kind=='triangle'
    p,q=word(x),word(y)
    u=(1-p)/(1-p*q)
    return pentad(u,q*u)
def four(h,a,b,v):
    h,a,b=map(word,(h,a,b))
    u=eps(1-T+scalar(v)*T)
    K=u*(1+h-1/a-1/b+(1-h*a*b)*u)/((1+1/h-a-b)*u+1-1/(h*a*b))
    return (h,one,a*K,b*K,u,K/(h*a*b*u)),K
def cut(x,D):
    return tuple(x[i] for i in D)+tuple(x[i] for i in range(6) if i not in D)
def decode(record):
    mode,*args=record
    if mode=='four':
        m,*a=args
        x,K=four(*a)
        for D,y in [((0,2,4),-1),((1,2,4),1),((0,3,4),1),((1,3,4),-1)]:
            yield s.Q(m)*y/2,cut(x,D),K
        return
    kind,m,a,b=args
    x,K=plain(kind,a,b)
    assert mode in ('J','1-J')
    if mode=='1-J':yield s.Q(m),x,K
    for t in combinations(range(1,6),2):
        yield (1 if mode=='J' else -1)*s.Q(m)/10,cut(x,(0,)+t),K
def validate(x,K):
    assert s.prod(x)==K**3 and sum(x)==K*sum(1/v for v in x)
    for v in x+(K,):
        assert v*bar(v)==1 and at(v,one)!=0 and at(v,F.zero)!=0
    assert all(at(x[i]*x[j]/K,one)!=1 for i,j in s.E)
def plus(D,w,m):
    r=str(w);z=str(1/w)
    if r!=z:D[min(r,z)]+=m if r<z else -m
def check():
    G,N,_=s.data();t,L,D,g=s.plan(G,N)
    block=next(s.cuts(t,L,g));m,h,a,b,c=block
    W=s.Counter();V=s.Counter();Z=s.Counter()
    for n,x,K in decode(('four',)+block):
        validate(x,K)
        Z[tuple(str(at(v,one)) for v in x+(K,))]+=n
        for i,j in s.E:
            plus(W,x[i]*x[j]/K,n)
            if s.cross(i,j):plus(V,x[i]*x[j]/K,n)
    for p,r in [(s.mul(h,a),-m),(a,m),(s.mul(h,b),m),(b,-m)]:plus(V,word(p),r)
    assert not any(W.values()) and not any(V.values()) and not any(Z.values())
    print('PASS  decoded a relative four-cut block, including exact sign and ordered endpoint')
    for kind,gen in [('pentad',s.high()),('pentad',s.low()),('pentad',s.transposition()),('triangle',s.repairs())]:
        m,a,b=next(gen)
        x,K=plain(kind,a,b)
        validate(x,K)
        W=s.Counter()
        for i,j in s.E:plus(W,x[i]*x[j]/K,-s.Q(3*m,5))
        for n,y,H in decode(('J',kind,m,a,b)):
            for i,j in s.E:
                if s.cross(i,j):plus(W,y[i]*y[j]/H,n)
        assert not any(W.values())
    print('PASS  decoded one high, low, transposition and repair term each, including the ten cuts')
if __name__=='__main__':check()
