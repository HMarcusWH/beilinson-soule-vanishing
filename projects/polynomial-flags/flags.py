"""Initial chamber test for Sp4 at split squarefree level.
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
            if all(vs[x[t]][3]==0 for t in range(s)):
                a[(2,c1.root(i))]=1
            if all(vs[x[t]][2:]==(0,0) for t in range(s)):
                a[(3,c2.root(i))]=1
            cols.append(a)
        return cols
    return n,columns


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


def run(folder,review):
    ncert=0
    for p,d in [(2,1),(3,1),(5,1),(2,2),(3,2),(5,2),(3,3)]:
        n,columns=data(p,d)
        print(f"F{p} d={d} orbits={n}",flush=True)
        oldrank=0
        total=0
        for s in range(-1,d+1):
            cols=columns(max(s,0))
            if s==-1:
                cols=[{k:v for k,v in c.items() if k[0]<2} for c in cols]
            keys=sorted(set().union(*cols))
            tag=f"q{p}-d{d}-"+("walls" if s<0 else f"s{s}")
            trace,small=reduce_size(cols)
            rows=sorted(set().union(*small))
            print("  pivots",len(trace),"residual",len(rows),len(small),flush=True)
            cert=proof(tag,"rank",dict(matrix=matrix(rows,small)),folder,review)
            rk=len(trace)+cert["replay"]["rank"]
            assert 0<rk<=n
            if s==-1:
                forest=Merge(len(keys));kd={k:i for i,k in enumerate(keys)}
                for c in cols:
                    assert sorted(c.values())==[-1,1]
                    x,y=c; forest.add(kd[x],kd[y])
                assert rk==len(keys)-len({forest.root(i) for i in range(len(keys))})
            if s>=0:
                total+=comb(d,s)*(p-1)**s*(n-rk)
            print(tag,len(keys),n,rk,n-rk,flush=True)
            ncert+=1
        print("top dimension",total,flush=True)
    print("checked",ncert,"certificates",flush=True)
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
