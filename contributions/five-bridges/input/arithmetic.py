"""Exact projective arithmetic. Tuples encode ordinary matrices, multiplied left to right."""
from fractions import Fraction as Q
from functools import lru_cache, cache
from itertools import permutations,combinations,product
from collections import Counter,defaultdict
from math import gcd,lcm,isqrt,prod
from pathlib import Path
import json
if not __debug__:raise RuntimeError('Assertions required')
one=1,0,0,1
def canon(a,b,c,d):
    v=(a,b,c,d)
    n=lcm(*(x.denominator for x in v))
    v=tuple((x.numerator*(n//x.denominator)) for x in v)
    a,b,c,d=v
    assert a*d!=b*c
    t=gcd(*v)*(1 if next(x for x in v if x)>0 else -1)
    return tuple(x//t for x in v)
def det(g):
    a,b,c,d=g
    return a*d-b*c
@lru_cache(None)
def inv(g):
    a,b,c,d=g
    return canon(d,-b,-c,a)
@lru_cache(80000)
def mul(g,h):
    a,b,c,d=g
    e,f,i,j=h
    return canon(a*e+b*i,a*f+b*j,c*e+d*i,c*f+d*j)
def productg(*gs):
    v=one
    for g in gs:v=mul(v,g)
    return v
def conj(g,h):return productg(g,h,inv(g))
def act(g,x):
    a,b,c,d=g
    y,z=(a,c) if x is None else (a*x+b,c*x+d)
    return Q(y,z) if z else None
def U(x):return canon(1,x,0,1)
def L(x):return canon(1,0,x,1)
def diag(x):return canon(x,0,0,1)
def fl(x):return canon(0,x,1,0)
def clean(c):return {x:n for x,n in c.items() if n}
def lin(*pairs):
    c=Counter()
    for a,d in pairs:
        for i,k in d.items():c[i]+=a*k
    return clean(c)
def plus(*ds):return lin(*[(1,d) for d in ds])
def norm(x):return abs(x.numerator*x.denominator)
def cle(x,m):
    assert x>0 and m>0
    while (d:=gcd(x,m))>1:x//=d
    return x
def chronological(G,w):
    g=one
    for a in w:
        assert 1<=abs(a)<=len(G)
        g=mul(G[a-1] if a>0 else inv(G[-1-a]),g)
    return g
def rev(w):return tuple(-i for i in reversed(w))
def sl(g):
    v=det(g)
    t=isqrt(v)
    assert t*t==v
    return tuple(Q(y,t) for y in g)
def gap(x):return tuple(x)
P=(2,3,11,13,23,29,233)
@cache
def factors(x):
    assert x
    l=[]
    for n,s in [(abs(x.numerator),1),(x.denominator,-1)]:
        for p in P:
            while n%p==0:l.append((p,s));n//=p
        assert n==1,(x,n)
    return tuple(l)
def wedge(a,b):
    v=Counter()
    for p,i in factors(Q(a)):
        for q,j in factors(Q(b)):
            if p!=q:v[min(p,q),max(p,q)]+=i*j*(1 if p<q else -1)
    return clean(v)
def reverse_cyclic(w,k):return w[k:]+w[:k]
