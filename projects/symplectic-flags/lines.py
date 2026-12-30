"""Prescribed completion-line relations over rational and positive-characteristic fields.

Coefficients of chains are always rational. In characteristic p the
labels are exact polynomials in a transcendental T, as coefficient tuples.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from itertools import combinations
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



def columns(d,mode):
    # r = (-1) at infinity, d finite terms with sum one.
    a=[(-1)**i*comb(d,i+1) for i in range(d)]
    assert sum(a)==1 and all(a)
    if mode.startswith("mod"):
        p=int(mode[3:])
        assert p in [2,3,5]
        zero=(0,)*(d*d)
        # b_j=T^j and x_i=T^(d*i). Blocks of width d do not overlap.
        def point(i,s):
            z=list(zero)
            for j in s:
                z[i*d+j]+=1
                z[j*d+j]-=1
            return tuple(v%p for v in z)
    else:
        zero=0
        b=[1 if mode=="packed" else (2*d+1)**i for i in range(d)]
        def point(i,s):
            return sum(b[j]*(i-j) for j in s)
    weights=Counter()
    for m in range(1,d+1):
        for s in combinations(range(d),m):
            u=tuple(point(i,s) for i in range(d))
            assert len(set(u))==d
            weights[u]+=(-1)**(m+1)
    vals=sorted(weights)
    assert all(weights.values())
    cols=[dict(zip(v,a)) for v in vals]
    target=Counter()
    for y,c in zip(vals,cols):
        for z,g in c.items():
            target[z]+=g*weights[y]
    assert {z:g for z,g in target.items() if g}=={zero:1}
    rows=sorted(target)
    assert len(cols)==(d*(d*d+5)//6 if mode=="packed" else 2**d-1)
    if mode!="packed":
        assert len(rows)==1+d*(2**(d-1)-1)
        hits=Counter(z for c in cols for z in c)
        assert hits.pop(zero)==d and set(hits.values())=={2}
    return rows,cols,[int(z==zero) for z in rows]

def run(args):
    n=0
    for mode in ["spaced","mod2","mod3","mod5","packed"]:
        for d in range(2, (11 if mode=="packed" else 7)+1):
            rows,cols,rhs=columns(d,mode)
            tag=f"{mode}-{d:02d}"
            dst=args.out/(tag+".json")
            old=json.loads(dst.read_bytes()) if args.replay else {}
            pack={}
            r=receipt(dict(matrix=matrix(rows,cols)),"rank",old.get("rank"))
            rank=r["replay"]["rank"]
            if mode!="packed":
                assert rank==len(cols)
            else:
                assert rank==len(rows)==1+d*(d-1)
            pack["rank"]=r
            sol=receipt(dict(matrix=matrix(rows,cols),rhs=rhs),"solve",old.get("solve"))
            assert sol["certificate"]["kind"]=="solve" and sol["replay"]["verdict"]=="solution"
            pack["solve"]=sol
            if mode!="packed":
                # Deleting a column with a forced nonzero coefficient
                # makes the same target inconsistent.
                bad=receipt(dict(matrix=matrix(rows,cols[1:]),rhs=rhs),"solve",old.get("drop"))
                assert bad["certificate"]["kind"]=="solve" and bad["replay"]["verdict"]=="inconsistent"
                pack["drop"]=bad
            print(tag,len(rows),len(cols),rank,sol["replay"],bad["replay"] if mode!="packed" else "-",flush=True)
            blob=json.dumps(pack,sort_keys=True,separators=(",",":")).encode()
            if args.replay:
                assert dst.read_bytes()==blob
            else:
                dst.write_bytes(blob)
            n+=len(pack)
    print("complete","review" if args.replay else "solve",n,flush=True)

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
    run(args)
