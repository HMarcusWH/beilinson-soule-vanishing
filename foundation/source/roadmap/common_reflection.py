"""Exact tests of the common reflection lemma on finite groups.

Matrix rows are inversion and marginal constraints after dividing by
diagonal translation. We use both tensor products and exterior cubes.
The ambient coordinate space retains every difference pair.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product, permutations, combinations
from pathlib import Path
import math
import json
import sys
import os

if not __debug__:
    raise RuntimeError("Enable assertions")

sys.path.insert(0,str(Path(__file__).resolve().parent))
import plane_switches as P


def tidy(c):
    return {i:a for i,a in c.items() if a}


def system(mod,sgn,ext):
    group=list(product(*(range(n) for n in mod)))
    zero=group[0]
    def sub(a,b):
        return tuple((x-y)%m for x,y,m in zip(a,b,mod,strict=True))
    def neg(a):
        return sub(zero,a)
    points=list(product(group,repeat=2))
    loc={a:i for i,a in enumerate(points)}
    cols=[]
    for x,y in points:
        b=Counter()
        b["x",x]+=1
        b["y",y]+=1
        b["z",sub(x,y)]+=1
        b["par",neg(x),neg(y)]+=1
        b["par",x,y]-=math.prod(sgn)
        if ext:
            b["12",x,y]+=1
            b["12",y,x]+=1
            b["13",x,y]+=1
            b["13",neg(x),sub(y,x)]+=1
        cols.append(tidy(b))
    rows=sorted({r for b in cols for r in b})

    def basis(sig):
        for x in group[1:]:
            if x>neg(x) or (x==neg(x) and sig<0):
                continue
            b=Counter()
            b[x]+=1
            b[neg(x)]+=sig
            b[zero]-=1+sig
            yield tidy(b)

    def column(a,b,c):
        v=Counter()
        for x,y,z in product(a,b,c):
            v[loc[sub(x,z),sub(y,z)]]+=a[x]*b[y]*c[z]
        return tidy(v)

    source=[]
    if not ext:
        for t in product(*(basis(s) for s in sgn)):
            source.append(column(*t))
    else:
        assert sgn==(-1,-1,-1)
        for t in combinations(basis(-1),3):
            v=Counter()
            for i,j,k in permutations(range(3)):
                sign=1 if (j-i)%3==1 else -1
                for m,r in column(t[i],t[j],t[k]).items():
                    v[m]+=sign*r
            source.append(tidy(v))
    assert all(not P.apply(cols,w) for w in source)
    return rows,cols,source


def pivots(source):
    # A spanning candidate for rows with predicted gap zero. No reliance
    # on modular elimination for a rational rank or a nonzero gap.
    A={}
    for i,w in enumerate(source):
        b={j:c%101 for j,c in w.items() if c%101}
        while b:
            k=min(b)
            if k not in A:
                x=pow(b[k],-1,101)
                A[k]={j:c*x%101 for j,c in b.items()}
                yield i
                break
            a=b[k]
            for j,c in A[k].items():
                t=(b.get(j,0)-a*c)%101
                if t:
                    b[j]=t
                else:
                    b.pop(j,None)


def check(mod,pat,folder,review):
    ext=(pat=="alt")
    sgn=(-1,-1,-1) if ext else tuple(1 if t=="+" else -1 for t in pat)
    rows,cols,source=system(mod,sgn,ext)
    path=folder/("c"+"x".join(map(str,mod))+"_"+pat+".json")
    prior=json.loads(path.read_bytes()) if review else {}
    idx=list(pivots(source)) if pat=="+++" else list(range(len(source)))
    rec=P.receipt(P.data(cols,rows,[source[i] for i in idx]),"gap",prior.get("gap"))
    r=rec["replay"]
    n=math.prod(mod)
    a=math.prod(math.gcd(2,m) for m in mod)
    b=math.prod(math.gcd(4,m) for m in mod)
    d=sgn.count(-1)
    if ext:
        assert 4*r["gap"]==(a-1)*(n-a)-(b-a)
    else:
        assert 2*r["gap"]==d*(a-1)*(n-a)+2*(d==2)*(a-1)*(a-2)
    doc=dict(gap=rec,moduli=mod,pattern=pat,kept=idx)
    blob=json.dumps(doc,sort_keys=True,separators=(",",":")).encode()
    if review:
        assert blob==path.read_bytes()
    else:
        path.write_bytes(blob)
    print("x".join(map(str,mod)),pat,len(rows),len(cols),len(source),r["gap"],flush=True)
    return r["gap"]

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
    answers=[]
    for mod in [(3,),(5,),(7,),(9,),(3,3),(11,),(13,),(4,),(6,),(8,),(4,2),(4,4),(2,2),(2,2,2),(10,),(12,)]:
        for pat in ("---","--+","-++","+++","alt"):
            answers.append(check(mod,pat,args.out,args.replay))
    assert len(answers)==80 and any(answers)
    print("complete","review" if args.replay else "solve",len(answers),sum(i>0 for i in answers))
