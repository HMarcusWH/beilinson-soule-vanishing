"""Hamilton quaternions over Q, split over Q(i). All colours are 3 mod 4."""
from functools import cache
from itertools import product,combinations
from collections import Counter,deque
from math import prod,isqrt,gcd
if not __debug__:raise RuntimeError('Assertions required')
primes=[3,7,11,19,23]
def hm(u,v):
    a,b,c,d=u;e,f,g,h=v
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def conj(u):
    a,b,c,d=u;return a,-b,-c,-d
def normQ(u):return sum(x*x for x in u)
def norm(a):return primes.index(normQ(M[a]))+1
def canon(g):
    k=gcd(*g)*(1 if next(u for u in g if u)>0 else -1)
    return tuple(a//k for a in g)
def alphabet(p):
    r=isqrt(p)
    return sorted(t for t in product(range(-r,r+1),repeat=4)
                  if normQ(t)==p and t[0]>0 and tuple(z%2 for z in t)==(1,0,1,1))
M={};L={}
for i,p in enumerate(primes,1):
    v=alphabet(p);assert len(v)==p+1
    L[i]=tuple(range(1+len(M),1+len(M)+len(v)))
    M.update(zip(L[i],v))
index={v:i for i,v in M.items()}
def neg(a):return index[conj(M[a])]
@cache
def across(a,b):
    v=hm(conj(M[a]),M[b])
    p=normQ(M[b])
    c,=[t for t in L[norm(b)] if all(x%p==0 for x in hm(conj(M[t]),v))]
    return c
def shift(c,d):return tuple(across(d,b) for b in c)
def flip(c,i):return tuple(neg(a) if j==i else across(c[i],a) for j,a in enumerate(c))
def omit(c,i):return c[:i]+c[i+1:]
def advance(c,idx):
    for i in idx:c=flip(c,i)
    return c
@cache
def canonical(c):
    if c in table:return table[c]
    o={c:1}
    for i in range(len(c)):
        more={flip(b,i):-v for b,v in o.items()}
        assert not more.keys()&o.keys()
        o.update(more)
    a=min(o)
    for b,s in o.items():table[b]=(a,s*o[a])
    return table[c]
table={}
def allmarked(S):return product(*(L[i] for i in S))
def cells(S):
    return [c for c in allmarked(S) if canonical(c)[0]==c]
def sparse(d):return {a:m for a,m in d.items() if m}
def emit(out,c,m):
    r,t=canonical(c);out[r]+=t*m
def boundary(x):
    out=Counter()
    for c,m in x.items():
        for i in range(len(c)):
            b=omit(c,i);t=(-1)**i*m
            emit(out,b,-t);emit(out,shift(b,c[i]),t)
    return sparse(out)
def prism(x,E):
    out=Counter()
    for c,m in x.items():
        for d in E:emit(out,c+(d,),m)
    return sparse(out)
def lap(x,E):
    out=Counter()
    for c,m in x.items():
        emit(out,c,len(E)*m)
        for d in E:emit(out,shift(c,d),-m)
    return sparse(out)
def reach(S,E):
    first=next(allmarked(S))
    paths={first:()};q=deque([first])
    while q:
        c=q.popleft()
        for d in E:
            b=shift(c,d)
            if b not in paths:
                paths[b]=paths[c]+(d,);q.append(b)
    return paths
if __name__=='__main__':
    for S in combinations(range(1,6),4):
        t,=set(range(1,6))-set(S)
        p=reach(S,L[t]);print(S,len(cells(S)),len(p),max(map(len,p.values())))
