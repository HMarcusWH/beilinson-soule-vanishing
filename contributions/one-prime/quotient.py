"""Independent unmarked cellular boundary over Q. No third-party dependencies.
Uses Lagrange interpolation, actual cube stabilizers and both faces of each
unmarked cell. It never uses the Hecke matrix or the cusp.py routines.
"""
import json
from pathlib import Path
from math import comb,prod
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict
if not __debug__: raise RuntimeError('Assertions required')
def rank(rows,p=1009):
    piv={}
    for row in rows:
        a={j:x%p for j,x in row.items()if x%p}
        while a:
            i=min(a);t=a[i]
            if i not in piv:
                inv=pow(t,-1,p)
                piv[i]={j:b*inv%p for j,b in a.items()}
                break
            for j,b in piv[i].items():
                a[j]=(a.get(j,0)-t*b)%p
                if not a[j]:del a[j]
    return len(piv)
class Quot:
    def __init__(self,q,S):
        self.q=q;self.S=S;self.k=len(S);self.orbit={}
    @lru_cache(maxsize=60000)
    def norm(self,n,t):
        q=self.q;s=self.S
        if n==0:
            L=list(dict.fromkeys(t))
            if len(L)<=3:return n,tuple([q,0,1][L.index(v)]for v in t)
            a,b,c=L[:3]
            def wedge(u,v):
                x,y=(1,0)if u==q else(u,1)
                z,w=(1,0)if v==q else(v,1)
                return (x*w-y*z)%q
            return n,tuple(q if x==a else wedge(x,b)*wedge(c,a)*pow(wedge(x,a)*wedge(c,b),-1,q)%q for x in t)
        A=[(x,a)for x,a in zip(s,t)if a!=q][:n+1]
        def polynomial(x):
            return sum(a*prod((x-z)*pow(y-z,-1,q)for z,_ in A if z!=y)for y,a in A)%q
        r=[(a-polynomial(x))%q if a!=q else q for x,a in zip(s,t)]
        j=next((v for v in r if v not in(0,q)),1)
        return n,tuple(q if a==q else a*pow(j,-1,q)%q for a in r)
    def other(self,c,i):
        n,t=c;q=self.q;a=t[i]
        l=list(t)
        for j,y in enumerate(t):
            d=(self.S[j]-self.S[i])%q
            if i==j:l[i]=0 if a==q or not n else q
            elif a==q:l[j]=q if y==q else d*y%q
            elif not n:l[j]=0 if y==q else q if y==a else d*pow(y-a,-1,q)%q
            elif y!=q:l[j]=(y-a)*pow(d,-1,q)%q
        return self.norm(n+1 if a==q or n==0 else n-1,tuple(l))
    def stab(self,c):
        n,t=c;q=self.q
        if n==0:
            return [q*(q*q-1),q*(q-1),q-1,1][min(3,len(set(t)))]
        l=sum(a!=q for a in t)
        return q**max(0,n+1-l)*((q-1)if all(a in (q,0)for a in t)else 1)
    def resolve(self,c):
        if c in self.orbit:return self.orbit[c]
        signs={c:1};todo=[c];bad=False
        while todo:
            b=todo.pop()
            for i in range(self.k):
                d=self.other(b,i)
                if d in signs:
                    if signs[d]!=-signs[b]:bad=True
                else:signs[d]=-signs[b];todo.append(d)
        assert 2**self.k%len(signs)==0
        assert all(self.stab(u)==self.stab(c)for u in signs)
        w=self.stab(c)*2**self.k//len(signs)
        for u,v in signs.items():self.orbit[u]=(c,0 if bad else v,w)
        return self.orbit[c]
    def count(self,n):
        q=self.q;k=self.k
        if n==0:
            # Burnside count by the exact size of a partition into equal labels.
            def parts(n,j):return int(n==0)if j==0 else 0 if n==0 else j*parts(n-1,j)+parts(n-1,j-1)
            return sum(parts(k,j)*prod(q+1-a for a in range(3,j))for j in range(1,k+1))
        return sum(comb(k,j)*(1+(q**max(0,j-n-1)-1)//(q-1))for j in range(k+1))
    def load(self,L,B):
        cells=[(n,tuple(t))for n,t in L]
        assert len(set(cells))==len(cells)==len(B)
        for n in range(self.k):
            assert self.count(n)==sum(a==n for a,t in cells)
        rows=dict(zip(cells,B));ch={}
        for c,v in rows.items():
            assert self.norm(*c)==c
            rep,sg,w=self.resolve(c)
            if c[0]>=self.k-1:assert not any(v)
            if any(v):
                assert rep in rows and sg and v==[sg*x for x in rows[rep]]
                if c==rep:ch[c]=[Q(x,w)for x in v]
        for c,(rep,sg,w)in self.orbit.items():
            if rep in ch:assert c in rows and rows[c]==[sg*x*w for x in ch[rep]]
        return ch
def boundary(X,C,faces):
    out=defaultdict(lambda:Q(0))
    for c,v in C.items():
        for i,Y in enumerate(faces):
            for e,h in ((c,-1),(X.other(c,i),1)):
                n,t=e
                rep,sg,_=Y.resolve(Y.norm(n,t[:i]+t[i+1:]))
                for j,a in enumerate(v):
                    if a and sg:out[i,rep,j]+=a*sg*h*(-1)**i
    return {k:v for k,v in out.items()if v}
def check(file):
    d=json.loads(file.read_text());q=d['q']
    S=tuple(range(5));X=Quot(q,S[:-1]);Y=Quot(q,S)
    faces=[Quot(q,S[:i]+S[i+1:]) for i in range(4)]+[X]
    top=X.load(d['old_cells'],d['basis']);five=Y.load(d['new_cells'],d['primitive'])
    assert not boundary(X,top,[Quot(q,X.S[:i]+X.S[i+1:])for i in range(4)])
    target={(4,c,i):a*d['denominator'] for c,v in top.items()for i,a in enumerate(v)if a}
    assert d['denominator']>0 and boundary(Y,five,faces)==target
    j=next(iter(five))
    bad=five.copy();del bad[j]
    err=boundary(Y,bad,faces)
    assert {k[0]for k in set(err)|set(target)if err.get(k)!=target.get(k)}==set(range(5))
    r=len(d['basis'][0]);assert rank([dict(enumerate(t))for t in d['basis']])==r
    L=[(n,tuple(t))for n,t in d['old_cells']];idx={c:i for i,c in enumerate(L)}
    def equations():
        for j,c in enumerate(L):
            n,t=c
            if n==3:yield {j:1}
            for i in range(4):
                a=defaultdict(int);a[j]=1
                u=X.other(c,i)
                if u in idx:a[idx[u]]+=1
                yield a
                a=defaultdict(int)
                for x in range(q+1):a[idx[X.norm(n,t[:i]+(x,)+t[i+1:])]]+=1
                yield a
    assert rank(equations())==len(L)-r
    print(q,'rank',r,'nonzero old orbits',len(top),'five-cell orbits',len(five),'full quotient boundary PASS',flush=True)
    Quot.norm.cache_clear()
if __name__=='__main__':
    for p in sorted(Path(__file__).parent.glob('q*.json')):check(p)
