"""Rebuild finite tests from Projective stars §5 and Plane models §4.
Python 3.10+ standard library. Sparse columns have signed integral entries.
"""
from itertools import permutations, combinations
from functools import reduce
from math import gcd
from collections import defaultdict, Counter
import json

def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def sign(t): return (-1)**sum(a>b for a,b in combinations(t,2))
def omit(t,i): return t[:i]+t[i+1:]
def clean(c): return {x:v for x,v in c.items() if v}
def accum(c,d,k=1):
    for x,v in d.items(): c[x]=c.get(x,0)+k*v
def term(c,t,v):
    if len(set(t))==len(t): c[tuple(sorted(t))]+=sign(t)*v
def bd(c):
    out=Counter()
    for t,v in c.items():
        for i in range(len(t)): out[omit(t,i)]+=(-1)**i*v
    return clean(out)
def lin(cols,x):
    c=Counter()
    for j,k in x.items(): accum(c,cols[j],k)
    return clean(c)
def reduce_cols(cols,relations=False):
    # Fraction-free operations over Q. When requested, carry coefficient vectors.
    piv={}; ker=[]
    for i,column in enumerate(cols):
        d=column.copy(); a={i:1} if relations else {}
        while d:
            k=min(d)
            if k not in piv:
                piv[k]=(d,a);break
            e,b=piv[k]; u,v=e[k],-d[k]
            d={x:w*u for x,w in d.items()}; accum(d,e,v); d=clean(d)
            if relations:
                a={x:w*u for x,w in a.items()}; accum(a,b,v); a=clean(a)
            g=reduce(gcd, (*d.values(),*a.values()),0)
            if g>1:
                d={x:w//g for x,w in d.items()}; a={x:w//g for x,w in a.items()}
        else:
            if relations: ker.append(a)
    return len(piv),ker
def rank(cols): return reduce_cols(cols)[0]
def binary_rank(cols):
    idx={}; piv={}
    for col in cols:
        v=0
        for r,x in col.items():
            if x%2: v ^= 1<<idx.setdefault(r,len(idx))
        while v:
            k=v.bit_length()
            if k in piv: v^=piv[k]
            else: piv[k]=v;break
    return len(piv)
def stars():
    # z is a Laurent monomial with four exponents, tagged separately from 0 and infinity.
    one=(0,)*4
    def path(t):
        p=[one]
        for j in t: p.append(add(p[-1],unit[j]))
        return tuple((0,)+x for x in p)
    def shift(q,g): return tuple(x if x[0] else (0,)+add(x[1:],g) for x in q)
    unit=[tuple(int(i==j) for j in range(4)) for i in range(4)]
    a=Counter(); w=[Counter() for _ in unit]
    for t in permutations(range(4)):
        term(a,path(t),sign(t));term(w[t[0]],path(t[1:]),sign(t))
    c=bd(a);assert len(c)==48 and not bd(c)
    cols={}; sol=[]
    for p in [(-1,), (1,)]:
        x=Counter()
        for i,wi in enumerate(w):
            b=bd({(p,)+t:v for t,v in wi.items()})
            assert not bd(b) and len(b)==18
            for q,v in b.items():
                x[q,one]+=v; x[q,neg(unit[i])]-=v
        x=clean(x); sol.append(x)
        for q,g in x:
            col=Counter({('u',shift(q,neg(g))):-1,('v',q):1})
            for t,v in bd({q:1}).items(): col['uv',g,t]=v
            cols[q,g]=dict(col)
        assert lin(cols,x)=={('u',t):v for t,v in c.items()}
    keys=list(cols); common=set(sol[0])&set(sol[1])
    assert len(common)==48 and all(sol[0][q]==sol[1][q] for q in common)
    target={('u',t):v for t,v in c.items()}
    def stats(menu):
        d=[cols[q] for q in menu]
        return [len(d),len(set().union(*d)),rank(d),rank([{k:v for k,v in a.items() if k not in target} for a in d]),rank(d+[target])]
    results=[stats(x) for x in sol+[keys,[k for k in keys if k not in common]]]
    assert results[:3]==[[120,384,120,119,120]]*2+[[192,564,191,190,191]]
    assert results[3][2:]==[143,143,144]
    return results

def planes(n,r,partner=False):
    # Section 4.1 lattice. A plane is named by H and its exceptional classes.
    basis=[tuple(int(i==j) for j in range(n+1)) for i in range(n+1)]
    H,*E=basis
    banned={sub(sub(H,E[2*i]),E[2*i+1]) for i in range(min(r,3))}
    if partner:
        assert n==7 and r==2
        a=sub(sub(H,E[0]),E[1]); ac=add(H,add(H,H))
        for e in E: ac=sub(ac,e)
        banned={a,sub(ac,a)}
    if r==4:
        b=add(H,add(H,H))
        for e in E+[E[-1]]: b=sub(b,e)
        banned.add(b)
    planes={H:tuple(sorted(E))}; stack=[H]; edges={}; cells=set()
    while stack:
        h=stack.pop(); es=planes[h]; neigh={}
        for t in combinations(es,3):
            gap=h
            for x in t: gap=sub(gap,x)
            h2=add(h,gap); es2=tuple(sorted(add(x,gap) if x in t else x for x in es))
            if h2 not in planes: planes[h2]=es2;stack.append(h2)
            else: assert planes[h2]==es2
            neigh[t]=h2
            key=tuple(sorted((h,h2))); tri=tuple(sorted(sub(h,x) for x in t))
            assert edges.setdefault(key,tri)==tri
        for four in combinations(es,4):
            cells.add(tuple(sorted([h]+[neigh[t] for t in combinations(four,3)])))
    good={h for h,es in planes.items() if not banned.intersection(es)}
    edges={k:t for k,t in sorted(edges.items()) if set(k)<=good}
    cells=sorted(k for k in cells if set(k)<=good)
    def fibre(h,u):
        # A coincident fibre contains two marks iff its line is one of the suppressed classes.
        return tuple(sorted([x for x in planes[h] if sub(h,x)==u or sub(u,x) in banned]))
    J={}; D={}
    for k,t in edges.items():
        j=Counter(); d=Counter()
        for h,eps in zip(k,[1,-1]):
            for i in range(3): j[h,omit(t,i)]+=eps*(-1)**i
            f=tuple(fibre(h,u) for u in t)
            if len(set(f))==3: d[h,tuple(sorted(f))]+=eps*sign(f)
        J[k]=dict(j);D[k]=dict(d)
    T=[]
    for cell in cells:
        # Pentad is the signed simplex on the five common ruling labels.
        labels=sorted(set().union(*(set(edges[k]) for k in combinations(cell,2))))
        assert len(labels)==5
        missing={h:next(i for i,u in enumerate(labels) if sub(h,u) not in planes[h]) for h in cell}
        z={k:(-1)**(missing[k[0]]+missing[k[1]]-1)*(1 if missing[k[0]]<missing[k[1]] else -1)
           for k in combinations(cell,2)}
        assert not lin(J,z)
        T.append(z)
    t=rank(T); lower=binary_rank(J.values())
    assert t+lower<=len(J)
    extra={}
    if (n,r) in [(6,3),(7,4)]:
        small=[k for k in J if n==6 or all(E[-1] in planes[h] for h in k)]
        assert len(small)==96
        a,ker=reduce_cols([J[k] for k in small],True)
        assert a==95 and len(ker)==1
        z={small[i]:v for i,v in ker[0].items()}
        assert len(z)==96 and not lin(J,z) and not lin(D,z)
        assert rank(T+[z])==t+1 and lower+t+1==len(J)
        extra={'nonpentad_support':len(z),'unmarked_support':len(lin(D,z))}
        # A sign error at a single face must break closure.
        key=small[0]; row=next(iter(J[key])); J[key][row]*=-1
        assert lin(J,z); J[key][row]*=-1
    else: assert t+lower==len(J)
    return dict(models=len(good),switches=len(J),pentads=len(T),rank_J=lower,rank_T=t,
                marked_gap=len(J)-lower-t,unmarked_gap=0,**extra)
if __name__=='__main__':
    data={'stars':stars()}
    for n,r in [(4,0),(5,0),(6,0),(6,3),(7,4)]:
        data[f'plane_{n}_{r}']=planes(n,r)
    print(json.dumps(data,indent=2))
