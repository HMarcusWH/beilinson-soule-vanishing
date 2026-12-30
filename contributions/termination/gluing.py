"""Finite orbit test for a chosen gluing of an ordered projective cycle over Q.
An occurrence is a pair (+1 or -1, tuple of five distinct points).
Use Fraction or int coordinates and None for infinity. A cycle in alternating
coinvariants can first be lifted with ordered_average, clearing denominators.
"""
from termination import Q,S,sign,perm,cr,omit,X,combinations
from collections import defaultdict,deque
from math import isqrt
from itertools import product

unit=(Q(1),Q(0),Q(0),Q(1))
def mat(a,b,c,d):
    assert a*d!=b*c
    v=tuple(map(Q,(a,b,c,d)))
    t=next(x for x in v if x)
    return tuple(x/t for x in v)
def mul(g,h):
    a,b,c,d=g;e,f,l,m=h
    return mat(a*e+b*l,a*f+b*m,c*e+d*l,c*f+d*m)
def inv(g):
    a,b,c,d=g
    return mat(d,-b,-c,a)
def act(g,x):
    a,b,c,d=g
    u,v=(a,c) if x is None else (a*x+b,c*x+d)
    return u/v if v else None
def apply(g,F):return tuple(act(g,x) for x in F)
def hv(x):return (Q(1),Q(0)) if x is None else (Q(x),Q(1))
def frame(F):
    # map infinity, zero, one to F[:3]
    (a,c),(b,d),(u,v)=map(hv,F[:3])
    L=u*d-v*b;R=a*v-c*u
    return mat(L*a,R*b,L*c,R*d)
def transport(F,H):
    g=mul(frame(H),inv(frame(F)))
    assert apply(g,F)==H
    return g
def fixed(g):
    assert g!=unit
    a,b,c,d=g
    # cX^2 + (d-a) X - b = 0
    if not c:return {None}|({b/(d-a)} if d!=a else set())
    D=(d-a)**2+4*b*c
    if D<0:return set()
    r=Q(isqrt(D.numerator),isqrt(D.denominator))
    if r*r!=D:return set()
    return {(a-d+r)/(2*c),(a-d-r)/(2*c)}
def orbit(gens):
    """Return one nonempty finite invariant subset, or None if none exists."""
    G=set(gens)-{unit}
    # A finite rational projective subgroup has size <= 12, see the note.
    seen={unit};todo=deque([unit])
    while todo and len(seen)<=12:
        h=todo.popleft()
        for g in G:
            t=mul(g,h)
            if t not in seen:
                seen.add(t);todo.append(t)
                if len(seen)>12:break
    if len(seen)<=12:
        O={act(g,None) for g in seen}
        assert all({act(g,p) for p in O}==O for g in G)
        return O
    # The group is infinite. An orbit of size >=3 would act faithfully
    # on a finite set. Every element squared fixes any orbit of size 1 or 2.
    H=next((g for g in G if mul(g,g)!=unit),None)
    if H is None:
        H=next(mul(g,h) for g,h in combinations(G,2) if mul(g,h)!=mul(h,g))
    candidates=fixed(mul(H,H))
    for k in (1,2):
        for U in combinations(candidates,k):
            if all({act(g,p) for p in U}==set(U) for g in G):return set(U)
    return None

def ordered_average(chain):
    """Clear the common 1/120. Supply integer coefficients."""
    return [(sign(h)*(1 if m>0 else -1),perm(P,h)) for m,P in chain for _ in range(abs(m)) for h in S]
def pair_faces(chain):
    groups=defaultdict(lambda:([],[]))
    for v,(m,P) in enumerate(chain):
        assert m in (-1,1) and len(P)==len(set(P))==5
        for i in range(5):
            F=omit(P,i)
            groups[cr(F)][int(m*(-1)**i<0)].append((v,i))
    pairs=[]
    for plus,minus in groups.values():
        if len(plus)!=len(minus):raise ValueError('ordered boundary does not vanish, try ordered_average first')
        pairs.extend(zip(plus,minus))
    return pairs
def analyze(chain,pairs=None):
    """Return components with the chosen trivializations and residual loops.
    Each pair of incidences is ((vertex, slot), (vertex, slot)). The first
    incidence is positive. Other matchings can be supplied explicitly.
    """
    chain=[(m,tuple(Q(x) if x is not None else None for x in P)) for m,P in chain]
    if pairs is None:pairs=pair_faces(chain)
    pairs=list(pairs)
    assert sorted(t for pair in pairs for t in pair)==list(product(range(len(chain)),range(5)))
    adj=defaultdict(list);edges=[]
    for k,((v,i),(w,j)) in enumerate(pairs):
        assert chain[v][0]*(-1)**i==1 and chain[w][0]*(-1)**j==-1
        g=transport(omit(chain[v][1],i),omit(chain[w][1],j))
        edges.append((v,w,g));adj[v].append((w,g,k));adj[w].append((v,inv(g),k))
    done=set();results=[]
    for root in range(len(chain)):
        if root in done:continue
        frame_at={root:unit};todo=deque([root]);tree=set();ids=set()
        while todo:
            v=todo.popleft();done.add(v)
            for w,g,k in adj[v]:
                ids.add(k)
                if w not in frame_at:
                    tree.add(k);frame_at[w]=mul(frame_at[v],inv(g));todo.append(w)
        loops={}
        for k in sorted(ids):
            v,w,g=edges[k]
            h=mul(mul(frame_at[w],g),inv(frame_at[v]))
            if k in tree:assert h==unit
            else:loops[k]=h
        results.append(dict(frames=frame_at,loops=loops,orbit=orbit(loops.values())))
    return results

if __name__=='__main__':
    A=mat(1,1,0,1);B=mat(1,0,1,1);D=mat(2,0,0,1)
    J=mat(0,1,1,0);R=mat(0,-1,1,1)
    assert orbit([A])=={None} and orbit([D,J])=={Q(0),None}
    assert orbit([A,B]) is None and len(orbit([R]))==3
    assert orbit([J,mul(D,J)])=={Q(0),None}
    assert orbit([mat(2,1,1,1)]) is None
    print('PASS  rational orbit tests for finite, fixed-point, invariant-pair and no-finite-orbit groups')
    C=[]
    for j in range(6):
        g=mat(j+1,1,j,1)
        C.append(((-1)**j,apply(g,omit(X,j))))
    parts=analyze(C)
    assert len(parts)==1 and len(parts[0]['loops'])==10 and set(parts[0]['loops'].values())=={unit}
    assert parts[0]['orbit']
    print('PASS  six separately reframed pentads, 15 face pairs, five tree edges and ten trivialized loops')
