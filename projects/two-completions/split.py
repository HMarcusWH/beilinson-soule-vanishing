"""Split-plane products for the four Sp4 chamber equations.
Every vector tuple is enumerated over the indicated prime field.
Chain coefficients, ranks and kernels are over the rationals.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from itertools import product,combinations
from math import comb
from pathlib import Path
from unittest.mock import patch
import os,json,sys
if not __debug__:
    raise RuntimeError("Run without -O")

def matrix(rows,cols):
    index={x:i for i,x in enumerate(rows)}
    return dict(rows=len(rows),columns=len(cols),entries=sorted(
        [[index[x],j,str(v)] for j,y in enumerate(cols) for x,v in y.items() if v]))


def receipt(task,op,prior):
    if prior is not None:
        cert=prior["certificate"]
    else:
        ans=getattr(L,"linear_"+op)(**task,detail=True)
        assert ans["verified"]
        cert=ans["certificate"]
    with patch.dict(os.environ,ENCABULATOR_NATIVE="",ENCABULATOR_LINEAR=""):
        replay=L.linear_check(certificate=cert,**task)
        assert replay["verified"] and replay["checker"]=="python"
        bad=deepcopy(task)
        key="J" if op=="gap" else "matrix"
        bad[key]["entries"][0][-1]=str(-int(bad[key]["entries"][0][-1]))
        try:
            L.linear_check(**bad,certificate=cert)
        except ToolFailure as e:
            assert e.code==Code.REJECTED
        else:
            raise AssertionError("altered sign accepted")
    return dict(certificate=cert,task=task,replay=replay["replay"])



def proof(tag,op,task,folder,review):
    path=folder/(tag+"-"+op+".json")
    prior=json.loads(path.read_bytes()) if review else None
    r=receipt(task,op,prior)
    blob=json.dumps(r,sort_keys=True,separators=(",",":")).encode()
    if review:
        assert path.read_bytes()==blob
    else:
        path.write_bytes(blob)
    return r


def vector_data(p):
    # coordinates x,y,z,t on e1,e2,f2,f1
    vs=list(product(range(p),repeat=4))[1:]
    ix={v:i for i,v in enumerate(vs)}
    def act(a):
        return [ix[tuple(j%p for j in a(*v))] for v in vs]
    def tor(u,w):
        return act(lambda x,y,z,t:(x*u,y*w,z*pow(w,-1,p),t*pow(u,-1,p)))
    maps=[
        act(lambda x,y,z,t:(x+y,y,z-t,t)),  # alpha
        act(lambda x,y,z,t:(x,y+z,z,t)),    # beta
        act(lambda x,y,z,t:(x+z,y+t,z,t)),  # alpha+beta
        act(lambda x,y,z,t:(x+t,y,z,t)),    # 2alpha+beta
        act(lambda x,y,z,t:(x,x+y,z,t-z)),  # -alpha
        act(lambda x,y,z,t:(x,y,z+y,t))]    # -beta
    maps.extend(tor(u,1) for u in range(2,p))
    maps.extend(tor(1,u) for u in range(2,p))
    def form(v,w):
        x,y,z,t=v
        a,b,c,d=w
        return (x*d+y*c-z*b-t*a)%p
    for g in maps:
        assert sorted(g)==list(range(len(vs)))
        basis=[ix[v] for v in vs if sum(v)==1]
        assert all(form(vs[i],vs[j])==form(vs[g[i]],vs[g[j]]) for i in basis for j in basis)
    return vs,maps

def orbits(p,d):
    vs,maps=vector_data(p)
    pos=maps[:4]+maps[6:]
    B={}; reps=[]
    for a in product(range(len(vs)),repeat=d):
        if a in B:
            continue
        i=len(reps);reps.append(a)
        B[a]=i
        queue=[a]
        for x in queue:
            for g in pos:
                y=tuple(g[t] for t in x)
                if y not in B:
                    B[y]=i;queue.append(y)
                else:
                    assert B[y]==i
    assert len(B)==len(vs)**d
    return vs,maps,B,reps

class Merge:
    def __init__(self,n):
        self.parent=list(range(n))
    def root(self,i):
        p=self.parent
        while p[i]!=i:
            p[i]=p[p[i]]
            i=p[i]
        return i
    def add(self,i,j):
        i,j=self.root(i),self.root(j)
        if i!=j:
            self.parent[max(i,j)]=min(i,j)

def data(p,d):
    vs,maps,B,reps=orbits(p,d)
    n=len(reps)
    w1,w2,c1,c2=[Merge(n) for _ in range(4)]
    for x,i in B.items():
        w1.add(i,B[tuple(maps[4][a] for a in x)])
        w2.add(i,B[tuple(maps[5][a] for a in x)])
        for k,r in enumerate(x):
            for j,g in enumerate(maps[:4]):
                if g[r]==r:
                    continue
                q=B[x[:k]+(g[r],)+x[k+1:]]
                if j!=1:
                    c1.add(i,q)
                if j!=0:
                    c2.add(i,q)
    def columns(s):
        cols=[]
        for i,x in enumerate(reps):
            a={(0,w1.root(i)):1,(1,w2.root(i)):-1}
            if all(vs[x[t]][3]==0 for t in range(d) if s[t]):
                a[(2,c1.root(i))]=1
            if all(vs[x[t]][2:]==(0,0) for t in range(d) if s[t]):
                a[(3,c2.root(i))]=1
            cols.append(a)
        return cols
    return vs,B,reps,columns


def reduce_size(cols):
    # Records unit pivots until both sides of the residual rank problem
    # are small enough for the independent Python checker.
    keys=sorted(set().union(*cols))
    out=[dict(c) for c in cols]
    trace=[]
    if max(len(keys),len(cols))>1900:
        # Pivot equations from the two walls first. The incidence
        # part of a column remains an oriented edge or zero.
        for u in keys:
            if u[0]>=2:
                break
            if len(out)<=900:
                break
            js=[j for j,c in enumerate(out) if c.get(u,0)]
            if not js:
                continue
            j=min(js,key=lambda j:len(out[j]))
            a=out[j]
            assert abs(a[u])==1
            trace.append([u,j,len(js)])
            for i in js:
                if i==j:
                    continue
                q=out[i][u]*a[u]
                for r,z in a.items():
                    out[i][r]=out[i].get(r,0)-q*z
                    if out[i][r]==0:
                        del out[i][r]
                assert u not in out[i]
            out.pop(j)
    return trace,out



def forest(cols):
    # The first two entries of each column give oriented edges.
    points=sorted(set(k for c in cols for k in c if k[0]<2))
    pos={q:i for i,q in enumerate(points)}
    adj=[[] for q in points]
    merge=Merge(len(points))
    out=[]
    for i,c in enumerate(cols):
        a,b=sorted(k for k in c if k[0]<2)
        assert c[a]==1 and c[b]==-1
        x,y=pos[a],pos[b]
        if merge.root(x)!=merge.root(y):
            merge.add(x,y)
            adj[x].append((y,i,1))
            adj[y].append((x,i,-1))
        else:
            todo=[(y,{i:1})]
            while todo:
                u,v=todo.pop()
                if u==x:
                    out.append(v);break
                for w,z,sign in adj[u]:
                    if z not in v:
                        todo.append((w,v|{z:sign}))
            else: raise ValueError("missing forest path")
    return out

def compose(cols,z):
    out=Counter()
    for i,x in z.items():
        for j,y in cols[i].items():
            out[j]+=x*y
    return {i:x for i,x in out.items() if x}

def rankone(p,d,s):
    vec=list(product(range(p),repeat=2))
    # Enumerate upper triangular orbits. Allow zero pairs at a proper subset.
    def trans(t):
        return [vec.index(tuple(b%p for b in t(*v))) for v in vec]
    def tor(u):
        return trans(lambda x,y:(x*u,y*pow(u,-1,p)))
    up=trans(lambda x,y:(x+y,y))
    lo=trans(lambda x,y:(x,x+y))
    maps=[up]+[tor(u) for u in range(2,p)]
    B={};reps=[]
    for a in product(range(len(vec)),repeat=d):
        if not any(a) or a in B: continue
        i=len(reps);reps.append(a)
        B[a]=i
        queue=[a]
        for x in queue:
            for g in maps:
                y=tuple(g[t] for t in x)
                if y not in B:
                    B[y]=i;queue.append(y)
                else: assert B[y]==i
    wall=Merge(len(reps));cusp=Merge(len(reps))
    for x,i in B.items():
        wall.add(i,B[tuple(lo[z] for z in x)])
        for k,r in enumerate(x):
            cusp.add(i,B[x[:k]+(up[r],)+x[k+1:]])
    cols=[]
    supp=[]
    for j,x in enumerate(reps):
        erase=any(vec[r][1] for j,r in enumerate(x) if s[j])
        mask=sum(1<<l for l,r in enumerate(x) if r)
        supp.append(mask)
        cols.append({(0,wall.root(j)):1,(1,-mask if erase else cusp.root(j)):-1})
    ker=forest(cols)
    for z in ker:
        assert not compose(cols,z)
        assert len({supp[j] for j in z})==1
    return [[vec[i] for i in v] for v in reps],[(supp[next(iter(z))],z) for z in ker]

def products(p,d,s,vs,B):
    W,ker=rankone(p,d,s)
    ix={v:i for i,v in enumerate(vs)}
    def pair(a,b):
        return B[tuple(ix[x,y,z,h] for (x,h),(y,z) in zip(a,b))]
    links={}
    def prod(i,j):
        if (i,j) not in links:
            links[i,j]=pair(W[i],W[j])
        return links[i,j]
    full=2**d-1
    for (m,v),(n,w) in combinations(ker,2):
        if m|n!=full: continue
        z=Counter()
        for i,x in v.items():
            for j,y in w.items():
                z[prod(i,j)]+=x*y
                z[prod(j,i)]-=x*y
        zz={i:x for i,x in z.items() if x}
        if zz: yield m,n,zz

def make_w(p,roots,vs,B,reps):
    # All p prime. The large cell at the active slot is v_i=f_1.
    # Use a normalised representative on each open orbit.
    d=len(roots)
    ix={v:i for i,v in enumerate(vs)}
    last=ix[(0,0,0,1)]
    adapted=[{} for _ in range(d)]
    for item,q in B.items():
        for r,v in enumerate(item):
            if last==v: adapted[r][q]=item
    def vec(x,y,z,h):
        return ix[x%p,y%p,z%p,h%p]
    def piv(x,y,z,h):
        # inverse Weyl changes sending e1 to the four coordinate positions
        return [(x,y,z,h),(y,x,h,z),(y,-h,x,z),(-h,y,z,x)]
    assert len({tuple(z%p for z in v) for v in piv(-1,0,0,0)})==4
    def raw(i,q,b):
        # Terms are triples (new vector orbit, shifts or values at i, sign).
        T=reps[q]
        v=vs[T[i]]
        if b:
            w=-pow(b,-1,p)
            x,y,z,h=v
            out=[];labels=[]
            for j,u in enumerate(T):
                if i==j:
                    out.append(vec(w*x,w*y,w*z,w*h)); labels.append(w%p)
                else:
                    a,c,l,m=vs[u]
                    t=pow(roots[j]-roots[i],-1,p)
                    f=x*m+y*l-z*c-h*a
                    e=w*t*f
                    out.append(vec(a+e*x,c+e*y,l+e*z,m+e*h))
                    labels.append((w*(t*f)**2)%p)
            yield B[tuple(out)],tuple(labels),1
        if q in adapted[i]:
            T=adapted[i][q]
            out=[];labels=[]
            for j,u in enumerate(T):
                if j==i:
                    out.append(piv(-1,0,0,0));labels.append(0)
                else:
                    x,y,z,h=vs[u]
                    t=(roots[j]-roots[i])%p; r=pow(t,-1,p)
                    out.append(piv(x*r+b*h,y,z,t*h))
                    labels.append((2*x*r*h+b*h*h)%p)
            for k,sign in enumerate([1,-1,1,-1]):
                yield B[tuple(vec(*w[k]) for w in out)],tuple(labels),sign
    return [[[list(raw(i,q,b)) for b in range(p)] for q in range(len(reps))] for i in range(d)]

def Weyl(p,tab,i,z):
    out=Counter()
    for (q,c),x in z.items():
        for r,l,sign in tab[i][q][c[i]]:
            cc=tuple(y if j==i else (c[j]+y)%p for j,y in enumerate(l))
            out[r,cc]+=sign*x
    return {i:x for i,x in out.items() if x}

def flip(p,vs,B,reps,i,z):
    ix={v:j for j,v in enumerate(vs)}
    sub=[ix[tuple(-x%p for x in v)] for v in vs]
    def tr(q):
        v=reps[q]; return B[v[:i]+(sub[v[i]],)+v[i+1:]]
    return {(tr(q),c):x for (q,c),x in z.items()}

def shift(p,i,z,a=1):
    return {(q,c[:i]+((c[i]+a)%p,)+c[i+1:]):x for (q,c),x in z.items()}

def testsample(p,d,tab,vs,B,reps,wall,z):
    assert not compose(wall,z)
    acc={}
    def w(i,a): return Weyl(p,tab,i,a)
    for i in range(d):
        s=w(i,z);acc[i]=s
        assert not compose(wall,s)
        f=flip(p,vs,B,reps,i,z)
        if w(i,s)!=f:
            dd=Counter(w(i,s));dd.subtract(f)
            raise AssertionError((i,"square",len(z),len(s),len(f),list((k,v) for k,v in dd.items() if v)[:6]))
        cur=z
        for _ in range(3):cur=w(i,shift(p,i,cur))
        # z -> W L(-1), trace -1.
        assert cur==z
        for j in range(i):
            assert w(j,s)==w(i,acc[j])
    return acc


from math import gcd


def primitive(v):
    if not v:return v
    d=gcd(*v.values())
    if v[min(v)]<0:d=-d
    if d!=1:return {i:x//d for i,x in v.items()}
    return v

def shrink(columns,leave=42):
    # Right and left indices are never renumbered during elimination.
    vv=[primitive(dict(c)) for c in columns if c]
    active=set(range(len(vv)))
    cols={}
    for i,v in enumerate(vv):
        for j in v:cols.setdefault(j,set()).add(i)
    order=[set() for _ in range(max(map(len,vv))+1)]
    for i,v in enumerate(vv):order[len(v)].add(i)
    def score(i):
        j=min(vv[i],key=lambda j:(len(cols[j]),abs(vv[i][j]),j))
        return len(cols[j]),abs(vv[i][j]),i,j
    rank=0
    while len(active)>leave and sum(bool(c) for c in cols.values())>leave:
        l=next(t for t,x in enumerate(order) if x)
        # Minimise the number of modifications, then prefer small pivots.
        _,_,i,j=min(score(i) for i in sorted(order[l])[:20])
        v=vv[i];a=v[j]
        active.remove(i);order[l].remove(i)
        for k in v:cols[k].remove(i)
        for h in sorted(cols[j]):
            u=vv[h]
            for k in u:cols[k].remove(h)
            order[len(u)].remove(h)
            b=u[j]
            w={k:x*a for k,x in u.items()}
            for k,x in v.items():
                q=w.get(k,0)-b*x
                if q:w[k]=q
                else:w.pop(k,None)
            assert j not in w
            vv[h]=primitive(w)
            if w:
                while len(order)<=len(w):order.append(set())
                order[len(w)].add(h)
                for k in w:cols[k].add(h)
            else:active.remove(h)
        assert not cols[j]
        rank+=1
    return rank,[vv[i] for i in sorted(active)]

def realify(vecs,keys):
    for v in vecs:
        for t in (0,1):
            z={}
            for q,(x,y) in v.items():
                if q not in keys:continue
                a,b=times(x,y,t)
                if a:z[q,0]=a
                if b:z[q,1]=b
            if z:yield z

def real(vs,keys):
    return [{q:a for q,(a,b) in v.items() if q in keys and a} for v in vs]

def rank_check(tag,items,target,folder,review,limit=42):
    n=len(items)
    n0=sum(len(z) for z in items)
    r,v=shrink(items,limit)
    row=sorted(set().union(*v))
    bits=max(abs(x).bit_length() for z in v for x in z.values())
    print(tag,"input",n,n0,"pivots",r,"end",len(row),len(v),sum(map(len,v)),"bits",bits,"aim",target-r,flush=True)
    if folder is not None:
        cert=proof(tag,"rank",dict(matrix=matrix(row,v)),folder,review)
        assert r+cert["replay"]["rank"]==target
    return r,v
from functools import lru_cache
import time

# Complex coefficients are a + b*xi, where xi^2+xi+1 = 0.
def at(data,j,v):
    a,b=data.get(j,(0,0)); x,y=v
    data[j]=(a+x,b+y)
def times(x,y,j):
    return ((x,y),(-y,x-y),(y-x,-x))[j%3]

class Span:
    M=1009
    X=374
    def __init__(self,indices):
        self.basis={}
        self.indices=indices
        assert (self.X**2+self.X+1)%self.M==0
        assert all(self.M%d for d in range(2,32))
    def add(self,z):
        p=self.M
        v={q:(a+self.X*b)%p for q,(a,b) in z.items() if q in self.indices and (a+self.X*b)%p}
        while v:
            i=min(v)
            x=v[i]
            if i not in self.basis:
                r=pow(x,-1,p)
                self.basis[i]={j:b*r%p for j,b in v.items()}
                return True
            for j,b in self.basis[i].items():
                a=(v.get(j,0)-x*b)%p
                if a:v[j]=a
                else:v.pop(j,None)
        return False

def run(folder,review):
    p=d=3
    vs,B,reps,cols=data(p,d)
    print("prepared",len(reps),flush=True)
    wall=forest(cols((0,0,0)))
    piv={next(iter(v)) for v in wall}
    assert len(piv)==len(wall)==792
    tab=make_w(p,range(d),vs,B,reps)
    start=time.monotonic()
    def now():return round(time.monotonic()-start,1)
    def step(z,i,h,k):
        assert h[:i]+h[i+1:]==k[:i]+k[i+1:]
        v={}
        for q,(x,y) in z.items():
            for b,part in enumerate(tab[i][q]):
                for r,delta,s in part:
                    e=h[i]*b-k[0]*delta[0]-k[1]*delta[1]-k[2]*delta[2]
                    at(v,r,times(x*s,y*s,e))
        return {q:x for q,x in v.items() if x!=(0,0)}
    @lru_cache(None)
    def raw(s):
        return sorted([{i:(x,0) for i,x in z.items()} for m,n,z in products(p,d,s,vs,B)],key=len)
    def cut(k):return tuple(int(bool(x)) for x in k)
    dims=[543,616,658,684]
    @lru_cache(None)
    def roots(s):
        span=Span(piv)
        return [v for v in raw(s) if span.add(v)]
    @lru_cache(None)
    def close(k,l):
        s=cut(k)
        if l==0:return roots(s)
        base=close(k,l-1)
        if len(base)==dims[sum(s)]:return base
        span=Span(piv)
        for z in base:assert span.add(z)
        out=base.copy()
        i=l-1
        for b in sorted(range(p),key=lambda b:(not b,b==k[i])):
            h=k[:i]+(b,)+k[i+1:]
            for z in close(h,l-1):
                y=step(z,i,h,k)
                if span.add(y): out.append(y)
                if len(out)==dims[sum(s)]:break
            if len(out)==dims[sum(s)]:break
        print("stage",k,l,len(out),sum(map(len,out)),now(),flush=True)
        return out
    keys=[(0,0,0),(1,0,0),(1,1,0),(1,2,0),(1,1,1),(1,1,2)]
    # Recompute the rank of the wall and cusp maps and the top dimension.
    ncert=0;total=0
    for j in range(4):
        k=keys[[0,1,2,4][j]]
        columns=cols(k)
        trace,small=reduce_size(columns)
        rows=sorted(set().union(*small))
        tag="cusp"+str(j)
        cert=proof(tag,"rank",dict(matrix=matrix(rows,small)),folder,review)
        rk=len(trace)+cert["replay"]["rank"]
        assert len(columns)-rk==dims[j]
        ncert+=1
        total+=dims[j]*comb(3,j)*2**j
    assert total==17607
    print("top dimension",total,flush=True)
    # Verify the group relations on representatives in each support size.
    def make(q,c):
        it=reps[q]; v=[vs[x] for x in it];r={}
        for (f,b),e in base[q].items():
            if f<2: keys=c
            elif f==2:keys=tuple(y if not t[3] else -1 for y,t in zip(c,v))
            else: keys=tuple(y if not any(t[2:]) else -1 for y,t in zip(c,v))
            r[f,b,keys]=e
        return r
    base=cols((0,0,0))
    class Wall:
        def __getitem__(self,key):
            return make(*key)
    checks=0
    for e in range(4):
        k=keys[[0,1,2,4][e]]
        for z in roots(k):
            zz={}
            for q,(x,y) in z.items():
                assert not y
                for c in product(range(2),repeat=e):
                    zz[q,c+(0,)*(3-e)]=x*(-1)**sum(c)
            testsample(p,d,tab,vs,B,reps,Wall(),zz)
            checks+=1
        print("representative checks",e,checks,now(),flush=True)
    assert checks==1873
    # Exact upper and lower bounds on the raw products.
    for j in range(4):
        k=keys[[0,1,2,4][j]]
        rank_check("raw"+str(j),real(raw(k),piv),[255,440,554,624][j],folder,review)
    # Any one Weyl change, projected to the trivial frequency.
    zero=(0,0,0)
    first=real(roots(zero),piv)
    for i in range(3):
        h=zero[:i]+(1,)+zero[i+1:]
        assert len(roots(h))==440
        for z in roots(h):
            y=step(z,i,h,zero)
            first.extend({q:a[l] for q,a in y.items() if q in piv and a[l]} for l in (0,1))
        for z in roots(zero):
            y=step(z,i,zero,zero)
            assert not any(b for a,b in y.values())
            first.extend(real([y],piv))
        rank_check("one"+str(i+1),first,[479,503,507][i],folder,review)
    for k in keys:
        v=close(k,2)
        assert len(v)==dims[sum(cut(k))]
        print("span",k,len(v),len(roots(cut(k))),now(),flush=True)
        rank_check("full"+"".join(map(str,k)),list(realify(v,piv)),2*len(v),folder,review)
    print("checked",ncert+13,"certificates",flush=True)
if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--engine",type=Path,required=True)
    p.add_argument("--native",type=Path)
    p.add_argument("--replay",action="store_true")
    args=p.parse_args()
    sys.path.insert(0,str(args.engine.resolve()/"companions"/"mcp"/"src"))
    from encabulator_mcp import linear as L
    from encabulator_mcp.failures import ToolFailure,Code
    if args.replay:
        os.environ.update(ENCABULATOR_LINEAR="",ENCABULATOR_NATIVE="")
    else:
        if args.native:
            os.environ["ENCABULATOR_NATIVE"]=str(args.native.resolve(strict=True))
        args.out.mkdir()
    run(args.out,args.replay)
