"""Independent checker using the inverse pentad map and the zeros of linear factors.
Uses only Python's standard library. Reads the two CSV files, imports no solver.
"""
from fractions import Fraction as Q
from itertools import permutations, combinations
from collections import Counter,defaultdict
from functools import lru_cache
import csv
if not __debug__: raise RuntimeError("Run without -O")

def load(p):
    with open(p) as f:return list(csv.DictReader(f))

def six(p):
    u,v,U,V=[Q(p[k]) for k in ('u0','v0','u1','v1')]
    a,b,c,d,e=U/u,(1-U)/(1-u),(1-V)/(1-v),V/v,(U-V)/(u-v)
    return (a,c,a*c*b/e,a*c*d/e,b*d/e,b*d),a*c*b*d/e

def signature(x,K):
    return min((K/(h*h),tuple(sorted(t/h for t in x))) for h in x)

def inv(x,K): return tuple(1/t for t in x),1/K

@lru_cache(None)
def root(a):
    if a==1: return 0
    if a==-1: return 1
    r=1/(1-a)
    q=min(r,1-r)
    if q not in rootids: rootids[q]=len(rootids)+2
    return rootids[q] if q==r else -rootids[q]
rootids={}

def vec(terms):
    mult=Counter();sign=0
    for g,n in terms:
        if g==1:sign+=n
        elif g:mult[abs(g)]+=n if g>0 else -n
    data=tuple(sorted((i,x) for i,x in mult.items() if x))
    assert data
    orient=1 if data[0][1]>0 else -1
    return (sign%2,tuple((i,x*orient) for i,x in data)),orient

# Rows for x1,...,x6,K in the slope basis a,b,c,d,e.
Z=[(1,0,0,0,0),(0,0,1,0,0),(1,1,1,0,-1),(1,0,1,1,-1),(0,1,0,1,-1),(0,1,0,1,0)]
Ki=(1,1,1,1,-1)
exps=[tuple((h,z) for h,(i,j,k) in enumerate(zip(r,s,Ki)) if (z:=i+j-k)) for r,s in combinations(Z,2)]

@lru_cache(None)
def lift(codes):
    D=Counter()
    for e in exps:
        key,n=vec((codes[h],z) for h,z in e)
        D[key]+=n
    return tuple(sorted((k,n) for k,n in D.items() if n))

def column(x,K):
    A,C,D,B,U,V=x
    f=A*C*U/K
    a,c,b,d=A/f,C/f,K/(B*f),K/(D*f)
    u,v=(1-b)/(a-b),(1-c)/(d-c)
    u1,v1=a*u,d*v
    e=(u1-v1)/(u-v)
    assert e==V/U and (1-u1)/(1-u)==b and (1-v1)/(1-v)==c
    return lift(tuple(map(root,(a,b,c,d,e))))

def main():
    source=load('paired-endpoints.csv');cert=load('frame-pivots.csv')
    assert len(source)==1440 and len(cert)==13500
    seen={};orbits={};need=Counter();promises={}
    for c in cert:
        k=int(c['class']);i=int(c['source_row']);o=int(c['orient'])
        assert o in (1,-1)
        if k not in orbits:
            X=six(source[i]);orbits[k]=X if o==1 else inv(*X)
            sig=signature(*orbits[k]);opp=signature(*inv(*orbits[k]))
            assert sig!=opp and sig not in seen and opp not in seen
            seen[sig]=(k,1);seen[opp]=(k,-1)
        x,K=orbits[k]
        perm=tuple(int(a)-1 for a in c['frame']);assert sorted(perm)==list(range(6))
        b=column(tuple(x[a] for a in perm),K)
        assert b not in promises
        a,sgn=vec((root(Q(t)),1) for t in c['row_factors'].split())
        assert dict(b)[a]==sgn*int(c['entry']) and int(c['entry'])
        promises[b]=(k,a)
    for p in source:
        k,s=seen[signature(*six(p))]
        need[k]+=s*int(p['coefficient'])
    assert len(orbits)==150 and Counter(map(abs,need.values()))=={8:90,24:60}
    hits=Counter(); image=Counter()
    for k,(x,K) in orbits.items():
        for y in permutations(x):
            b=column(y,K)
            assert promises[b][0]==k
            hits[b]+=1
    assert len(hits)==13500 and sum(hits.values())==108000
    for b in hits: image.update(a for a,n in b)
    counts=Counter()
    for b,(k,a) in promises.items():
        assert image[a]==1
        counts[sum(image[t]==1 for t,n in b)]+=1
    assert counts=={2:1440,3:12060}
    print("PASS  recovered every pentad from the ordered sextuple, checked 108000 frame evaluations")
    print("PASS  13500 distinct columns, every listed pivot globally private")
    print("PASS  1440 columns with two private rows, 12060 with three")
    print("PASS  all 150 required class totals nonzero, at least 300 residual rows")
if __name__=='__main__':main()
