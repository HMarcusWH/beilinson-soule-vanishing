"""Sharp univariate exterior relations, using integer divisors and rational jets.

Production uses RE2. Review rebuilds every matrix, uses the Python checker
alone, and requires rejection of a sign change for every certificate.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import gcd,lcm,prod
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



def add(*values):
    t=Counter()
    for v,m in values:
        t.update({k:b*m for k,b in v.items()})
    return {i:z for i,z in t.items() if z}

def minus(v,w):
    return add((v,1),(w,-1))

def together(v,w):
    return add((v,1),(w,1))

def exterior(v,w):
    t=Counter()
    for i,a in v.items():
        for j,b in w.items():
            if i!=j:
                t[min(i,j),max(i,j)]+=a*b*(1 if i<j else -1)
    return {a:z for a,z in t.items() if z}

def clear(v):
    u=lcm(*(x.denominator for x in v.values()))
    w={k:int(a*u) for k,a in v.items() if a}
    g=gcd(*w.values())
    assert g>0
    return {k:x//g for k,x in w.items()}

def power(v,a):
    return {x:prod(v[i] for i in x)
            for x in combinations_with_replacement(sorted(v.keys()),a)}

def generate(mode,bound):
    # A term stores the sign, the divisor vectors of f and 1-f,
    # its value at a regular point and d log(f) there. At each step
    # a free ordinate y adds the three independent classes y,1-y,x-y.
    data=[(1, {0:1},{1:1},Q(2),{0:Q(1,2)})]
    for j in range(1,bound):
        if mode in ("line","breadth"):
            k=0
        elif mode=="nested":
            k=len(data)-2 if j>1 else 0
        elif mode=="varied":
            k=(j*j*7+j+3)%len(data)
        else:
            raise ValueError(mode)
        c,X,X1,x,dx=data.pop(k)
        assert x not in (0,1)
        y=Q(j+2)
        while x==y:y+=1
        Y,Y1,D=({3*j-1+i:1} for i in range(3))
        dy={j:1/y}
        A,A1=minus(Y,X),minus(D,X)
        B,B1=minus(X1,Y1),minus(D,Y1)
        C,C1=together(A,B),minus(B1,X)
        a,b=y/x,(1-x)/(1-y)
        da=minus(dy,dx)
        db=add((dx,-x/(1-x)),(dy,y/(1-y)))
        terms=[(c,Y,Y1,y,dy),(-c,A,A1,a,da),
               (c,C,C1,a*b,together(da,db)),(-c,B,B1,b,db)]
        data=(terms+data) if mode=="line" else (data+terms)
        if j==1:
            data=[(1,{0:1},{1:1},Q(2),{0:Q(1,2)})]+[
                (-s,v,w,p,d) for s,v,w,p,d in data]
            # In line mode follow the last new coordinate.
            if mode=="line":
                data[0],data[1]=data[1],data[0]
        yield j+1,data

def write_case(tag,j,data,out,review):
    n=len(data)
    assert n==3*j-1
    assert all(x not in (0,1) for _,_,_,x,_ in data)
    wedge=[exterior(v,w) for _,v,w,_,_ in data]
    assert all(wedge)
    assert not add(*[(t,s) for t,(s,*_) in zip(wedge,data)])
    vec=[clear(v) for *_,v in data]
    assert len({tuple(sorted((k,x*(1 if v[min(v)]>0 else -1)) for k,x in v.items())) for v in vec})==n
    val,pack=[],{}
    dest=out/(tag+"-%02d.json"%j)
    prior=json.loads(dest.read_bytes()) if review else {}
    for kind,cols,r in [("exterior",wedge,n-1)]+[
            ("order%d"%a,[power(v,a) for v in vec],r)
            for a,r in [(1,j),(2,2*j-1),(3,n-1),(4,n)]]:
        rows=sorted(set().union(*(c.keys() for c in cols)))
        task=dict(matrix=matrix(rows,cols))
        cert=receipt(task,"rank",prior.get(kind))
        assert cert["replay"]["rank"]==r,(j,tag,kind,r,cert["replay"])
        val.append(r)
        pack[kind]=cert
    blob=json.dumps(pack,sort_keys=True,separators=(",",":")).encode()
    if review:
        assert dest.read_bytes()==blob
    else:
        dest.write_bytes(blob)
    print(tag,j,n,*val,flush=True)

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
    for mode in ("line","breadth","nested","varied"):
        for j,data in generate(mode,8 if mode=="nested" else 20):
            if j in (2,3,4,5,6,8,10,12,16,20):
                if mode!="line" and j==2:continue
                write_case(mode,j,data,args.out,args.replay)
    print("complete","review" if args.replay else "solve")
