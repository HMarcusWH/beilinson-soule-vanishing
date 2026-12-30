"""Finite cubical chains on R^3/L, L in the sum-zero plane.
A basis consists of the FIRST TWO components of each translation, in mesh units.
The third component is forced. A cell key is (lower_vertex, increasing_axis_tuple).
"""
from fractions import Fraction as Q
from collections import defaultdict, Counter
from functools import lru_cache

if not __debug__: raise RuntimeError("Enable assertions")

def add(c,k,v):
    c[k]=c.get(k,0)+v
    if not c[k]:del c[k]
def plus(*terms):
    out={}
    for n,z in terms:
        for a,b in z.items():add(out,a,n*b)
    return out
def shift(v,i,t):
    return tuple(x+t*(i==j) for j,x in enumerate(v))

class Torus:
    def __init__(self,basis=()):
        self.basis=tuple(map(tuple,basis));r=len(self.basis)
        assert all(len(u)==2 and any(u) and all(type(x)==int for x in u)for u in self.basis)
        assert r<=2
        if r==2:
            (a,b),(c,d)=self.basis
            assert a*d!=b*c
            self.index=abs(a*d-b*c)
    @lru_cache(None)
    def base(self,x,y):
        if not self.basis:return (x,y)
        a,b=self.basis[0]
        if len(self.basis)==1:
            i=x//a if a else y//b
            return x-i*a,y-i*b
        c,d=self.basis[1]
        i=(d*x-c*y)//(a*d-b*c)
        j=(a*y-b*x)//(a*d-b*c)
        return x-i*a-j*c,y-i*b-j*d
    def vertex(self,v):
        x,y=self.base(v[0],v[1])
        return (x,y,sum(v)-x-y)
    def chain(self,terms):
        out={}
        for v,I,n in terms:
            assert len(v)==3 and all(type(t)==int for t in v)
            assert tuple(sorted(set(I)))==I and set(I)<=set(range(3))
            add(out,(self.vertex(v),I),Q(n))
        return out
    def d(self,z):
        terms=[]
        for (v,I),n in z.items():
            for j,i in enumerate(I):
                J=I[:j]+I[j+1:]
                terms.extend([(shift(v,i,1),J,(-1)**j*n),(v,J,(-1)**(j+1)*n)])
        return self.chain(terms)
    def plane(self,level=0):
        """One unit of flux, on a rank-two quotient, oriented 12 - 13 + 23."""
        assert len(self.basis)==2
        reps={self.base(0,0)};stack=list(reps)
        while stack:
            x,y=stack.pop()
            for u in (self.base(x+1,y),self.base(x,y+1)):
                if u not in reps:reps.add(u);stack.append(u)
        assert len(reps)==self.index
        return self.chain(((x,y,level-x-y),I,Q(s,self.index))for x,y in reps
                          for I,s in [((0,1),1),((0,2),-1),((1,2),1)])
    def flux(self,z):
        return sum((n for (v,I),n in z.items()if I==(0,1)),Q(0))
    def fill(self,z):
        """Fill a finite 2-cycle, or return its exact nonzero obstruction."""
        if any(len(I)!=2 or v!=self.vertex(v) for v,I in z)or self.d(z):
            raise ValueError('input must be a canonical two-cycle')
        f=self.flux(z)
        if f:return None,f
        fibers=defaultdict(dict)
        for ((x,y,t),I),n in z.items():
            if I==(0,1):fibers[x,y][t]=n
        out={}
        for (x,y),a in fibers.items():
            assert not sum(a.values())
            c=Q(0)
            for t in range(min(a),max(a)+1):
                c-=a.get(t,0)
                if c:out[(x,y,t),(0,1,2)]=c
            assert not c
        assert self.d(out)==z
        return out,Q(0)

def divergence(edges,weights):
    result={}
    for (x,y),m in zip(edges,weights,strict=True):
        add(result,x,-m);add(result,y,m)
    return result

def forest_order(edges):
    """Peel the graph. Returns the edge order and the possibly nonempty core."""
    inc=defaultdict(Counter)
    for i,(x,y) in enumerate(edges):
        inc[x][i]+=1;inc[y][i]+=1
    leaves=[v for v in inc if sum(inc[v].values())==1]
    core=set(range(len(edges)));order=[]
    while leaves:
        x=leaves.pop()
        if not inc[x]:continue
        i=next(iter(inc[x]));order.append(i);core.remove(i)
        for v in edges[i]:
            del inc[v][i]
            if sum(inc[v].values())==1:leaves.append(v)
    return order,sorted(core)
