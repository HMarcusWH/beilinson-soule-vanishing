"""Oriented incidence checks for the anchor identity. Symbols use five-term rewrites.
No computation of K-groups or of equality of general subfields is performed.
"""
from collections import Counter,defaultdict
from itertools import permutations, product, combinations
import json
if not __debug__:raise RuntimeError('Run without -O')
def sign(a):return (-1)**sum(x>y for x,y in combinations(a,2))
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def cube():
    for x in product(range(2),repeat=5):
        yield tuple((i,y) for i,y in enumerate(x)),[(0,)*4]*5,(-1)**sum(x)
def torus(m=3):
    for x in product(range(m),repeat=4):
        for p in permutations(range(4)):
            u=[x]
            for i in p:u.append(tuple(a+(j==i) for j,a in enumerate(u[-1])))
            yield tuple(tuple(a%m for a in v) for v in u),[tuple(a//m for a in v) for v in u],sign(p)
def test(generator,flip=False):
    facets=defaultdict(list); charts=[]; words=Counter();nodes=set()
    for i,(V,L,orientation) in enumerate(generator()):
        assert len(set(V))==5 and frozenset(V) not in nodes
        nodes.add(frozenset(V))
        charts.append(dict(zip(V,L)))
        word=tuple(diff(b,a) for a,b in zip(L,L[1:]))
        if all(any(v) for v in word):words[word]+=orientation
        for j in range(5):
            f=V[:j]+V[j+1:]
            facets[tuple(sorted(f))].append((i,orientation*(-1)**j*sign(f),f))
    if generator==torus:
        unit=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
        assert dict(words)=={tuple(unit[i] for i in p):sign(p) for p in permutations(range(4))}
    def a(i):return int(flip and i==0) # two distinct fixed points of the diagonal
    def u(i,t):
        g=charts[i]
        return (a(i),t,tuple(diff(g[x],g[t[0]]) for x in t))
    def expand(i,q): # s_Q = sum (-1)^j u(a_i,Q\j)
        for j in range(4):
            t=q[:j]+q[j+1:]
            yield u(i,t),(-1)**j
    z=Counter(); d=Counter(); res=Counter();delta=Counter()
    def tri(A,B,C,s,c):
        d[B,C,s]+=c;d[A,C,s]-=c;d[A,B,s]+=c
    bad=0;count=0
    for q,pair in facets.items():
        assert len(pair)==2
        (i,c,f0),(j,c1,f1)=sorted(pair);assert c==-c1 and f0==f1
        assert len({diff(charts[i][x],charts[j][x]) for x in q})==1
        P,Q,B,D=('P',i),('P',j),('B',i),('B',j)
        s=('s',q); z[P,Q,s]+=c
        tri(P,Q,D,s,c);tri(P,B,D,s,-c);count+=2
        if a(i)==a(j):
            assert list(expand(i,q))==list(expand(j,q))
            for t,h in expand(i,q):
                tri(B,D,('C',t),t,h*c);count+=1
        else:
            bad+=1;res[B,D,s]+=c
            for b,node,eps in [(i,B,-1),(j,D,1)]:
                for t,h in expand(b,q):res[node,('C',t),t]+=eps*h*c
    # Compare z - dT - residual, rewriting s on a vertical leg at its own endpoint.
    for X,m in [(z,1),(d,-1),(res,-1)]:
        for (A,B,s),v in X.items():
            if not v:continue
            if s[0]=='s' and (A[0],B[0]) in [('P','B'),('B','B')]:
                if A[0]=='P':assert A[1]==B[1]
                for t,h in expand(A[1],s[1]):delta[A,B,t]+=v*m*h
            else:delta[A,B,s]+=v*m
    assert not any(delta.values())
    bd=Counter()
    for (A,B,s),v in res.items():
        for N,m in [(B,1),(A,-1)]:
            if s[0]=='s':
                for t,h in expand(N[1],s[1]):bd[N,t]+=v*h*m
            else:bd[N,s]+=v*m
    assert not any(bd.values()) and bad==(5 if flip else 0)
    assert count==6*len(facets)-4*bad
    return dict(model=generator.__name__,changed_anchor=flip,nodes=len(nodes),edges=len(facets),
        nondegenerate_words=len(words),triangles=count,defects=bad,
        residual_terms=sum(v!=0 for v in res.values()),identity=True,residual_closed=True)
if __name__=='__main__':print(json.dumps([test(g,b) for g in (cube,torus) for b in (False,True)],indent=2))
