"""Oriented cubes of PGL2 over a rational function field. Python 3.12."""
import itertools as it
import fractions,math
from collections import Counter
import sympy as sp
from functools import lru_cache
class Cubes:
 def __init__(self,q,S=(0,1,2,3),aux=4):
    assert q>4 and sp.isprime(q) and len(set(S+(aux,)))==len(S)+1
    self.q=q; self.S=S;self.aux=aux;self.k=len(S);self.r=range(q+1)
    self.cells=[(n,t)for n in range(self.k) for t in self.reps(n)]
    self.idx={c:i for i,c in enumerate(self.cells)}
 def reps(self,n):
    if n==0:
        q=self.q
        def rec(t,w):
            if len(t)==self.k:yield t;return
            for a in dict.fromkeys(t):
                yield from rec(t+(a,),w)
            if w<3:yield from rec(t+((q,0,1)[w],),w+1)
            else:
                for a in self.r:
                    if a not in t:yield from rec(t+(a,),w+1)
        yield from rec((),0);return
    for m in it.product([0,1],repeat=self.k):
        l=[i for i,x in enumerate(m)if x];q=self.q
        t=[0 if x else q for x in m];yield tuple(t)
        for j in range(n+1,len(l)):
            for u in it.product(range(q),repeat=len(l)-j-1):
                a=t.copy();a[l[j]]=1
                for i,b in zip(l[j+1:],u):a[i]=b
                yield tuple(a)
 def canonical(self,n,t):
    q=self.q
    if n==0:
        l=list(dict.fromkeys(t));m=dict(zip(l,(q,0,1)))
        if len(l)>3:
            a,b,c=l[:3]
            def sub(x,y):return (x-y)%q if q not in (x,y) else 1 if x==q else q-1
            for x in l[3:]:
                m[x]=(sub(x,b)*sub(c,a)*pow(sub(x,a)*sub(c,b),-1,q))%q
        return tuple(m[x] for x in t)
    a=list(t);s=self.S; J=[i for i,x in enumerate(a) if x!=q]
    for h,i in enumerate(J[:n+1]):
        def mult(j):return math.prod(s[j]-s[l]for l in J[:h])%q
        c=a[i]*pow(mult(i),-1,q)%q
        for j in J[h:]:a[j]=(a[j]-c*mult(j))%q
    d=next((x for x in a if x not in (0,q)),1)
    return tuple(x*pow(d,-1,q)%q if x!=q else x for x in a)
 def get(self,n,t):
    return self.idx[n,self.canonical(n,t)]
 def step(self,n,t,v,x):
    q=self.q
    if x==q:
        return n+1,tuple(0 if s==v else q if y==q else y*(s-v)%q for s,y in zip(self.S,t))
    if n>0:
        return n-1,tuple(q if s==v or y==q else (y-x)*pow(s-v,-1,q)%q for s,y in zip(self.S,t))
    return 1,tuple(0 if s==v or y==q else q if x==y else (s-v)*pow(y-x,-1,q)%q for s,y in zip(self.S,t))
 def flip(self,c,i):
    n,t=c
    return self.step(n,t,self.S[i],t[i])
 def mat(self):
    q=self.q;r=len(self.cells);rows=[];tags=[]
    def add(vals,tag):
        row=[0]*r
        for n,t in vals:
            if n<self.k:row[self.get(n,t)]+=1
        if any(row):rows.append(row);tags.append(tag)
    for n,t in self.cells:
        assert self.canonical(n,t)==t
        if n==self.k-1:add([(n,t)],'tail')
        for i in range(self.k):
            s=self.flip((n,t),i)
            b,u=self.flip(s,i)
            assert b==n and self.canonical(b,u)==t
            add([(n,t),s],'flip')
            add(((n,t[:i]+(y,)+t[i+1:])for y in self.r),'face')
    self.tags=tags
    return sp.Matrix(rows)
 def T(self,v):
    ans=[]
    for n,t in self.cells:
        ans.append(sum(v[self.get(b,u)] if b<self.k else 0 for b,u in
         (self.step(n,t,self.aux,x)for x in self.r)))
    return sp.Matrix(ans)
 def run(self):
    M=self.mat();B=M.nullspace()
    print(self.q,M.shape,len(B),flush=True)
    if not B:return
    U=sp.Matrix.hstack(*B)
    V=sp.Matrix.hstack(*(self.T(v)for v in B))
    assert M*V==sp.zeros(M.rows,len(B))
    ind=U.T.rref()[1]
    T=U[list(ind),:].inv()*V[list(ind),:]
    assert U*T==V
    print(T.charpoly().as_expr(),((self.q+1)*sp.eye(len(B))-T).det(),flush=True)
if __name__=='__main__':
 for q in (5,7,11,13,17,19,23,29,31):Cubes(q).run()
