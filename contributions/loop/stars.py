"""Finite two-position corrections over Q(T). Star_i is the sum at vertex i.
The proof also works over infinite fields, even in characteristic two.
"""
from decode import one,T,eps,at,bar,validate,plus,scalar
from fractions import Fraction as Q
from itertools import count,combinations
from math import prod
from collections import Counter
if not __debug__:raise RuntimeError('Assertions are required')
def unit_at(q):
    return eps(1-T+scalar(q)*T)
def residue(v):return at(v,one)
def factor(h,a):return (1-h*a)/(1-a)
def recover(h,u):return (1-u)/(h-u)
def parameter(h,t):return residue((t-1)/(h-1))
def pair_terms(h,a,b):
    # Yield the three generators for F_h(a)+F_h(b).
    A=factor(h,a);B=factor(h,b);r=A/B
    x=parameter(h,A);rho=residue((r-1)/(h-1))
    assert rho and x not in (0,1)
    pairs=[(a,1/(h*b))];seen=[x]
    for j in count(2):
        u=unit_at(Q(j));p=factor(h,u);z=parameter(h,p)
        if z-rho in (0,1) or any(z==y or z==1-y+rho for y in seen):continue
        pairs.append((u,1/(h*recover(h,p/r))));seen.append(z)
        if len(pairs)==3:break
    for i,j,sgn in [(0,1,1),(0,2,1),(1,2,-1)]:
        roots=pairs[i]+tuple(1/(h*v) for v in pairs[j])
        K=1/(h*prod(roots))
        yield Q(sgn,2),(h,one)+tuple(K*v for v in roots),K
def repair(h,a):
    if h==one:return
    assert h*bar(h)==1 and residue(h)==1 and a*bar(a)==1 and residue(a)!=1
    v=[]
    for i in count(2):
        if residue(a)!=i:v.append(unit_at(Q(i)))
        if len(v)==2:break
    b,c=v
    for p,q,sgn in [(a,b,1),(a,c,1),(b,c,-1)]:
        for m,x,K in pair_terms(h,p,q):
            yield m*sgn/2,x,K
            yield -m*sgn/2,(x[1],x[0])+x[2:],K

def verify(h,a):
    E=list(combinations(range(6),2));stars=[Counter() for _ in range(6)]
    G=Counter();Z=Counter();n=0
    for m,x,K in repair(h,a):
        n+=1
        validate(x,K)
        Z[tuple(str(residue(w)) for w in x+(K,))]+=m
        for i,j in E:
            w=x[i]*x[j]/K
            plus(G,w,m);plus(stars[i],w,m);plus(stars[j],w,m)
    assert n==18 and not any(G.values()) and not any(Z.values())
    assert any(stars[0].values())
    for i,s in enumerate((1,-1)):
        plus(stars[i],h*a,-s);plus(stars[i],a,s)
    assert not any(any(C.values()) for C in stars)
    print('PASS  18 ordered terms, 270 labels, zero endpoint and full sum, prescribed vertex transfers')
if __name__=='__main__':
    h=eps(1+T*T*(1-T))
    verify(h,unit_at(Q(7)))
    verify(h,-one)
