"""Finite projective chains with rational coefficients and PGL2 maps.
C_j consists of alternating j-tuples. All row keys are literal points
except in project(), where an orientation and projectivity are removed.
"""
from collections import Counter, defaultdict
from itertools import permutations, combinations
from functools import lru_cache
from gluing import mat,mul,inv,unit,apply,act,transport,orbit,cr,sign,omit,Q,frame
from math import factorial
if not __debug__:raise RuntimeError('Assertions are required')
def key(x):return (x is None, x if x is not None else Q(0))
def sort(t):return tuple(sorted(t,key=key))
def norm(t):
    if len(set(t))!=len(t):return 0,()
    a=sort(t)
    return sign(tuple(a.index(i) for i in t)),a
def clean(C):return {t:n for t,n in C.items() if n}
def chain(rows):
    c=Counter()
    for n,t in rows:
        a,u=norm(t)
        if a:c[u]+=n*a
    return clean(c)
def single(*t):return chain([(Q(1),t)])
def lin(*terms):
    c=Counter()
    for a,v in terms:
        for t,n in v.items():c[t]+=n*a
    return clean(c)
def diff(v,w):return lin((1,v),(-1,w))
def d(v):return chain((n*(-1)**i,omit(t,i)) for t,n in v.items() for i in range(len(t)))
def cone(x,v):return chain((n,(x,)+t) for t,n in v.items())
def move(g,v):return chain((n,apply(g,t)) for t,n in v.items())
def weight(v):return sum(abs(n) for n in v.values())
def supp(v):return sort({x for t in v for x in t})
def avg_cone(v,anchors):
    if not anchors:
        assert not v
        return {}
    return lin(*[(Q(1,len(anchors)),cone(x,v)) for x in anchors])
@lru_cache(None)
def project_key(t):
    assert len(t)>=4
    # The first three slots fix a projectivity. Sort the remaining
    # coordinates in that frame. Keep the permutation parity.
    r=None;S=set()
    for a in permutations(range(len(t)),3):
        F=tuple(t[i] for i in a)
        rest=sorted((cr(F+(t[i],)),i) for i in range(len(t)) if i not in a)
        z=tuple(x for x,i in rest)
        h=sign(a+tuple(i for x,i in rest))
        if r is None or z<r:r=z;S={h}
        elif r==z:S.add(h)
    return r,(sum(S) if len(S)==1 else 0)
def project(v):
    D=Counter()
    for t,m in v.items():
        z,h=project_key(t);D[z]+=m*h
    return clean(D)
@lru_cache(None)
def generic(t):
    assert len(t)>=4
    return len({cr(u) for u in permutations(t,4)})==6*len(list(combinations(t,4)))
def delta(G,F):
    assert len(G)==len(F)
    return lin(*[(1,diff(move(g,v),v)) for g,v in zip(G,F)])
def fox(G,rel):
    """Letters in chronological order. Signed generator 1 is G[0].
    The value of [1,2] acts by G[1] G[0]. Group ring entries are
    reduced by exact PGL equality before counting active occurrences.
    """
    D=[Counter() for g in G]
    for j,r in enumerate(rel):
        P=unit
        for a in r:
            assert 0<abs(a)<=len(G)
            i=abs(a)-1
            if a>0:
                D[i][j,P]+=1;P=mul(G[i],P)
            else:
                P=mul(inv(G[i]),P);D[i][j,P]-=1
        if P!=unit:raise ValueError('word is not a relator')
    return [clean(row) for row in D]
def operator(D,T):
    return [lin(*[(n,move(g,T[j])) for (j,g),n in row.items()]) for row in D]
def boundary(F):return list(map(d,F))
def vdiff(F,H):
    assert len(F)==len(H)
    return [diff(f,h) for f,h in zip(F,H)]
def assemble(C,G,F,D,T,Qlift,x,y):
    # All checks are on actual tuples, including newly produced rows.
    assert d(C)==delta(G,F),'face transport'
    assert boundary(F)==operator(D,T),'triangle equations'
    assert boundary(Qlift)==boundary(T),'edge lift'
    assert not any(operator(D,Qlift)),'new transported terms did not cancel'
    V=vdiff(T,Qlift)
    assert not any(boundary(V))
    R=[cone(x,v) for v in V]
    U=vdiff(F,operator(D,R))
    assert not any(boundary(U)) and delta(G,U)==d(C)
    B=[cone(x,u) for u in U]
    closed=diff(C,delta(G,B))
    assert not d(closed)
    L=cone(y,closed)
    assert d(L)==closed and diff(C,d(L))==delta(G,B)
    return L,B
def support_rule(D,T):
    W=boundary(T)
    assert not any(operator(D,W))
    Qlift=[avg_cone(w,supp(w)) for w in W]
    assert boundary(Qlift)==W
    return Qlift,operator(D,Qlift)
