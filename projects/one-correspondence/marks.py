"""Separate exact tests for descent on products, simultaneous motion,
and the two entries of a marked rank-two first jet. The coefficients
of every incidence calculation are rational. Run without -O.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from itertools import product,combinations
from math import comb,prod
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


class Checker:
    def __init__(self,out,replay):
        self.out=out
        self.replay=replay
        self.count=0
    def check(self,tag,keys,cols,expect):
        task=dict(matrix=matrix(keys,cols))
        cert=proof(tag,"rank",task,self.out,self.replay)
        self.count+=1
        rk=cert["replay"]["rank"]
        assert rk==expect,(tag,rk,expect)
        return rk

def steps(check,r):
    tag="x".join(map(str,r))
    V=list(product(*[range(n) for n in r]))
    def dist(x,y):
        return sum(a!=b for a,b in zip(x,y))
    E=[(x,y) for x,y in combinations(V,2) if dist(x,y)==1]
    F=[(x,y) for x,y in combinations(V,2) if dist(x,y)==len(r)]
    def inc(H):
        return [{x:-1,y:1} for x,y in H]
    n=len(V)
    # When all coordinates are binary the simultaneous graph is a matching.
    m=prod(a for a in r if a==2)
    components=max(1,m//2)
    e=check.check(tag+"-edges",V,inc(E),n-1)
    f=check.check(tag+"-full",V,inc(F),n-components)
    # Enumerate axis triangles, then all commuting squares.
    def face(*vs):
        z={}
        for x,y in zip(vs,vs[1:]+vs[:1]):
            z[min(x,y),max(x,y)]=1 if x<y else -1
        assert len(z)==len(vs) and z.keys()<=edges
        bd=Counter()
        for (x,y),a in z.items():
            bd[x]-=a
            bd[y]+=a
        assert not any(bd.values())
        return z
    edges=set(E)
    tri=[];sq=[]
    def repl(x,i,b):
        return x[:i]+(b,)+x[i+1:]
    for x in V:
        for i,b in enumerate(x):
            for j,k in combinations(range(b+1,r[i]),2):
                tri.append(face(x,repl(x,i,j),repl(x,i,k)))
            for l in range(i+1,len(r)):
                for a,c in product(range(b+1,r[i]),range(x[l]+1,r[l])):
                    y=repl(x,i,a);z=repl(x,l,c)
                    sq.append(face(x,y,repl(y,l,c),z))
    erank=sum((n//b)*comb(b-1,2) for b in r)
    tri_rank=check.check(tag+"-tri",E,tri,erank) if tri else 0
    boundary=check.check(tag+"-faces",E,tri+sq,len(E)-n+1)
    # Each axis transition is tested. For each fixed auxiliary
    # coordinate use every possible pair of distinct alternatives.
    paths=0
    for x,y in E:
        opts=[[(b,a)] if a!=b else list((c,d) for c in range(t) for d in range(t)
                                           if c!=a and d!=c and d!=a)
              for a,b,t in zip(x,y,r)]
        expect=prod((t-1)*(t-2) for a,b,t in zip(x,y,r) if a==b)
        count=0
        for seq in product(*opts):
            a,b=zip(*seq)
            p=[x,a,b,y]
            assert all(dist(u,v)==len(r) for u,v in zip(p,p[1:]))
            d=Counter()
            for u,v in zip(p,p[1:]):
                d[u]-=1
                d[v]+=1
            assert {k:v for k,v in d.items() if v}=={x:-1,y:1}
            count+=1
        assert count==expect
        paths+=count
    print(tag,"V",n,"axis",len(E),"full",len(F),"ranks",e,f,tri_rank,boundary,
          "gap",len(E)-e-tri_rank,"lifts",paths,flush=True)
def jets(check,p):
    # Enumerate the reduction g0 and the trace-zero tangent A.
    # Work with g = (I + t A) g0 over F_p[t]/t^2. The output coset
    # mark is calculated from g e. The group acts on this input
    # by right multiplication by a member of the two-lattice subgroup.
    base=[v for v in product(range(p),repeat=4) if (v[0]*v[3]-v[1]*v[2])%p==1]
    tangent=list(product(range(p),repeat=3))
    def mark(a,c,b,d):
        # column (a,c)+t(b,d); projective normalization by the first nonzero slot
        det=(a*d-c*b)%p
        z=pow(a or c,-1,p)
        return (a*z%p,c*z%p,(det-1)*z*z%p)
    labels=Counter()
    H=[];S=[]
    seen=0
    for a,b,c,d in base:
        for x,y,z in tangent:
            r,s=(x*a+y*c)%p,(z*a-x*c)%p
            key=mark(a,c,r,s)
            labels[key]+=1
            # Verify T g T^-1 at its two negative powers. Here T=1+N/t.
            # The coefficient at -2 is -c, at -1 the upper right is d-a-s.
            ok=(c==0 and (d-a-s)%p==0)
            assert ok==(key==mark(1,0,0,0))
            if ok:
                H.append((a,s))
                if (a*s)%p: seen+=1
            if key[2]==0:
                S.append(key)
    size=len(base)*p**3
    assert len(labels)==p*(p+1) and len(set(labels.values()))==1
    assert len(H)*len(labels)==size and len(set(H))==p-1
    assert bool(seen)==(p>3)
    assert len(S)==size//p
    # Verify the scalar relation independent of the enumeration above.
    raw=[(a,b,c) for a,b in product(range(p),repeat=2) if a or b for c in range(p)]
    def proj(w):
        a,b,c=w; z=pow(a or b,-1,p)
        return (a*z%p,b*z%p,(c-1)*z*z%p)
    fibers={}
    for v in raw: fibers.setdefault(proj(v),[]).append(v)
    assert set(fibers)==set(labels)
    for (a,b,c) in raw:
        assert set(fibers[proj((a,b,c))])=={
            (a*l%p,b*l%p,(1+l*l*(c-1))%p) for l in range(1,p)}
    r=check.check("p"+str(p)+"-flags",list(labels),
        [{proj(v):1} for v in raw],len(labels))
    if p>2:
        check.check("p"+str(p)+"-scalars",raw,
            [{w:-1,v:1} for w,*vs in fibers.values() for v in vs],len(raw)-r)
    print("SL2",p,"elements",size,"subgroup",len(H),"flags",len(labels),
          "wrong unshifted tests",seen,flush=True)

def run(folder,review):
    ck=Checker(folder,review)
    for r in [(2,2),(2,2,2),(2,3),(3,3),(3,4),(3,3,3),
              (3,3,4),(4,4,4),(3,3,3,3),(5,5),(6,6)]:
        steps(ck,r)
    for p in (2,3,5,7): jets(ck,p)
    print("checked",ck.count,"certificates",flush=True)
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
