"""Independent verifier for fox.json. Standard library only.
No cube, generator-rewriting or homology routines imported.
"""
from pathlib import Path
from math import gcd,isqrt
from collections import Counter
from itertools import product
from functools import lru_cache
import json
if not __debug__:raise RuntimeError('Assertions required')
def gaussian():
    G={}
    for p in (3,7,11,19,23):
        r=isqrt(p)
        L=[(a,b,c,d)for a in range(1,r+1,2)for b,c,d in product(range(-r,r+1),repeat=3)
           if a*a+b*b+c*c+d*d==p and not b%2 and c%2 and d%2]
        assert len(L)==p+1
        for g in L:G[len(G)+1]=g
    def step(v,g):
        a,b,c,d=G[abs(g)]
        if g<0:b,c,d=-b,-c,-d
        x,y,z=v
        # Hamilton matrix [[a+bi,c+di],[-c+di,a-bi]]
        m=a*x-b*y+c*z;n=b*x+a*y+d*z
        u=-c*x-d*y+a*z;w=-c*y+d*x-b*z
        if not (u or w):return (1,0,0)
        x,y,z=m*u+n*w,n*u-m*w,u*u+w*w
        k=gcd(x,y,z);return (x//k,y//k,z//k)
    return step,((1,0,0),(0,0,1),(1,0,1))
def functions():
    def code(x,y):return x%7+(y%7)*7
    add=[[code(i%7+j%7,i//7+j//7)for j in range(49)] for i in range(49)]
    mul=[[code(i%7*(j%7)-i//7*(j//7),i%7*(j//7)+i//7*(j%7))for j in range(49)] for i in range(49)]
    inv=[0]+[v.index(1)for v in mul[1:]]
    conj=[code(i%7,-(i//7))for i in range(49)]
    def trim(v):
        while v and not v[-1]:v.pop()
        return v
    def div(v,r):
        # Remove t-r from a polynomial known to have this factor.
        if not v:return []
        w=[0]*(len(v)-1);s=0
        for i in range(len(v)-1,0,-1):
            s=w[i-1]=add[v[i]][mul[r][s]]
        assert not add[v[0]][mul[r][s]]
        return w
    def step(V,g):
        p,q=V
        a=g if g>0 else mul[6][-g];b=conj[a]
        r=inv[mul[a][b]]
        # Apply [[1,at],[conjugate(a),1]]. A common factor divides 1-N(a)t.
        u=list(p)+[0]*max(0,len(q)+1-len(p))
        v=list(q)+[0]*max(0,len(p)-len(q))
        for i,s in enumerate(q):u[i+1]=add[u[i+1]][mul[a][s]]
        for i,s in enumerate(p):v[i]=add[v[i]][mul[b][s]]
        u,v=trim(u),trim(v)
        def van(f):
            t=0
            for x in reversed(f):t=add[x][mul[r][t]]
            return t==0
        if van(u) and van(v):u,v=div(u,r),div(v,r)
        scale=inv[(v or u)[-1]];assert scale
        return tuple(mul[scale][x]for x in u),tuple(mul[scale][x]for x in v)
    return step,(((1,),()),((),(1,)),((1,),(1,)))
def clean(x):return {t:n for t,n in x.items()if n}
def boundary(x):
    v=Counter()
    for c,m in x.items():
        for i in range(len(c)):v[c[:i]+c[i+1:]]+=(-1)**i*m
    return clean(v)
def run(path,field):
    step,test=field()
    d=json.loads(path.read_bytes());slots=d['slots'];m=d['old']
    assert len(set(slots))==len(slots)==m+1
    def raw(i):
        assert 0<abs(i)<=m+1
        return slots[i-1]if i>0 else -slots[-i-1]
    pool={};P=[]
    def record(v):
        i=pool.setdefault(v,len(pool))
        if i==len(P):P.append(v)
        return i
    for j,w in enumerate(d['points']):
        x=test[0]
        for g in reversed(w):x=step(x,g)
        assert record(x)==j
    @lru_cache(800000)
    def push(x,i):return record(step(P[x],raw(i)))
    def data(rows,k):
        v={tuple(t):n for n,*t in rows}
        assert len(v)==len(rows)
        assert all(n and tuple(sorted(set(t)))==t and len(t)==k and min(t)>=0 and max(t)<len(d['points'])for t,n in v.items())
        return v
    def move(v,i):
        out={}
        for A,n in v.items():
            B=tuple(push(x,i)for x in A)
            flips=sum(a>b for k,a in enumerate(B)for b in B[k+1:])
            out[tuple(sorted(B))]=(-1)**flips*n
        return out
    def fox(words,vec,r):
        assert len(words)==len(vec)
        out=[Counter()for _ in range(r)]
        for w,x in zip(words,vec):
            t=x
            checks=test
            for i in w:
                assert 1<=abs(i)<=r
                checks=tuple(step(z,raw(i))for z in checks)
                if i>0:out[i-1].update(t)
                t=move(t,i)
                if i<0:out[-1-i].subtract(t)
            assert t==x and checks==test
        return list(map(clean,out))
    C=data(d['C'],5);F=[data(x,4)for x in d['F']]
    R=d['R'];A=d['A']
    assert len(F)==m
    disp=Counter()
    for i,x in enumerate(F,1):
        disp.update(move(x,i));disp.subtract(x)
    assert clean(disp)==boundary(C)
    T=[data(x,3)for x in d['T']];U=[data(x,3)for x in d['Q']]
    assert fox(R,T,m)==list(map(boundary,F))
    assert list(map(boundary,U))==list(map(boundary,T))+[{}for _ in A]
    assert not any(fox(R+A,U,m+1))
    # Negative controls for wrong coefficients and the missing transport row.
    i=next(i for i,x in enumerate(U)if x and any(abs(k)==m+1 for k in (R+A)[i]))
    t=next(iter(U[i]));old=U[i][t];U[i][t]*=-1
    assert boundary(U[i])!=boundary(T[i]if i<len(T)else {})
    U[i][t]=old
    for i in range(len(R),len(R+A)):
        if not U[i] or not any(abs(k)==m+1 for k in (R+A)[i]):continue
        row=fox([(R+A)[i]],[U[i]],m+1)[-1]
        if row:break
    else:raise AssertionError('no active added row')
    # Removing this closed column preserves the prescribed dQ, but DQ now has a nonzero new row.
    assert not boundary(U[i])
    print('PASS direct',field.__name__,'points visited',len(P),'relations',len(R+A),'transport rows',m+1,
          'perturbed boundary rejected, omitted column',i,'leaves',len(row),'terms on added row')
if __name__=='__main__':
    run(Path('fox.json'),functions)
    run(Path('rational/fox.json'),gaussian)
    run(Path('square.json'),functions)
    run(Path('rational/square.json'),gaussian)
