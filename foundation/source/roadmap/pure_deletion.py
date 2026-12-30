"""Two deletion operators for the pure cubic group.

Use group rings of finite abelian groups as a sign check. The central
map alone is compared with all invariant five-list columns. The
calculation makes no assumption that the two maps have the same span.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product, combinations
import json
import os
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

sys.path.insert(0,str(Path(__file__).resolve().parent))
import plane_switches as P


def tidy(c):
    return {i:a for i,a in c.items() if a}


def system(mod):
    T=list(product(*(range(n) for n in mod)))
    zero=T[0]
    def sub(a,b):
        return tuple((x-y)%m for x,y,m in zip(a,b,mod,strict=True))
    def total(l):
        return tuple(sum(a[i] for a in l)%m for i,m in enumerate(mod))
    # degree one. Basis in the p-summand indexed by x < p-x
    pairs=list(combinations(T,2))
    loc1={a:i for i,a in enumerate(pairs)}
    add=[{u:1,v:-1} for u,v in pairs]
    # degree two. [m]-[0] times the triangle 0,p,q
    triples=[(m,p,q) for m in T[1:] for p,q in combinations(T[1:],2)]
    loc2={a:i for i,a in enumerate(triples)}
    gamma=[]
    for m,p,q in triples:
        c=Counter()
        for u,v,w in [(zero,p,q),(p,q,zero),(q,zero,p)]:
            for t,sgn in [(m,1),(zero,-1)]:
                for a,d in [(w,sgn),(v,-sgn)]:
                    x=sub(t,a)
                    y=sub(u,x)
                    if x!=y:
                        c[loc1[min(x,y),max(x,y)]]+=d if x<y else -d
        gamma.append(tidy(c))
    # degree three. Difference at an ordered pair of ends m < n
    switches=[]
    boundary=[]
    for l in combinations(T,3):
        p,q,r=l
        for m in T:
            n=sub(total(l),m)
            if m>=n:
                continue
            switches.append((m,l))
            c=Counter()
            for u,v,s in [(q,r,1),(p,r,-1),(p,q,1)]:
                if u==zero:
                    continue
                if m!=zero:
                    c[loc2[m,u,v]]+=s
                if n!=zero:
                    c[loc2[n,u,v]]-=s
            boundary.append(tidy(c))
    loc3={a:i for i,a in enumerate(switches)}

    def faces(m,l):
        c=Counter()
        for i,j in combinations(range(5),2):
            t=tuple(u for a,u in enumerate(l) if a not in (i,j))
            d=(-1)**(i+j-1)
            c[sub(m,l[i]),t]+=d
            c[sub(m,l[j]),t]-=d
        return c

    fixed=[]
    full=[]
    for l in combinations(T,5):
        for m in T:
            n=sub(total(l),m)
            if m>n:
                continue
            c=faces(m,l)
            if m!=n:
                c.update(faces(n,l))
            for (u,t),b in c.items():
                assert c[sub(total(t),u),t]==-b
            w={loc3[k]:v for k,v in c.items() if k in loc3 and v}
            full.append(w)
            if m==n:
                fixed.append(w)

    for A,B in ((add,gamma),(gamma,boundary),(boundary,full)):
        for v in B:
            assert not P.apply(A,v)
    return dict(first=P.data(add,T,gamma),
                second=P.data(gamma,range(len(add)),boundary),
                central=P.data(boundary,range(len(gamma)),fixed),
                enlarged=P.data(boundary,range(len(gamma)),full))


def check(mod,folder,replay):
    cases=system(mod)
    label="x".join(map(str,mod))
    gaps={}
    for name,task in cases.items():
        path=folder/("c"+label+"_"+name+".json")
        old=json.loads(path.read_bytes()) if replay else None
        if mod==(3,3) and name in ("central","enlarged"):
            # Avoid a large list of duals at index nine. The integral
            # composition is tested above before certifying both ranks.
            r={k:P.receipt(dict(matrix=task[k]),"rank",old[k] if replay else None)
               for k in ("J","S")}
            r["replay"]={"gap":task["J"]["columns"]-sum(r[k]["replay"]["rank"] for k in ("J","S"))}
        else:
            r=P.receipt(task,"gap",old)
        blob=json.dumps(r,sort_keys=True,separators=(",",":")).encode()
        if replay:
            assert blob==path.read_bytes()
        else:
            path.write_bytes(blob)
        d=r["replay"]["gap"]
        gaps[name]=d
        print(label,name,task["J"]["rows"],task["J"]["columns"],task["S"]["columns"],d,flush=True)
    assert all(gaps[k]==0 for k in ("first","second","enlarged"))
    return gaps["central"]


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
    P.L,P.ToolFailure,P.Code=L,ToolFailure,Code
    if args.replay:
        os.environ.update(ENCABULATOR_LINEAR="",ENCABULATOR_NATIVE="")
    else:
        if args.native:
            os.environ["ENCABULATOR_NATIVE"]=str(args.native.resolve(strict=True))
        args.out.mkdir()
    results=[check(mod,args.out,args.replay)
             for mod in [(5,),(6,),(7,),(8,),(4,2),(2,2,2),(9,),(3,3)]]
    print("complete","review" if args.replay else "solve",len(results),results)
