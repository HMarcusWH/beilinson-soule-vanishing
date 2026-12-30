"""Orbit degrees and equivariant transporters. Integral and rational tests.

Run transporters.py first to re-enumerate the pair classes from root reflections.
Use --replay to exclude both producers, including the native executable.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from unittest.mock import patch
from fractions import Fraction
from pathlib import Path
import os,json,sys
if not __debug__:
    raise RuntimeError("Enable assertions")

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
        bad[key]["entries"][0][-1]*=-1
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

def run(folder,review):
    data=json.loads(Path(__file__).with_name("transporters.json").read_bytes())
    totals=Counter(); counts=Counter()
    for block in data:
        n,r,b=block["n"],block["order"],int(block["partner"])
        assert sum(t['orbit'] for t in block['pairs'])==block["single_orbit"]
        for j,t in enumerate(block["pairs"]):
            s=t["min_index"]
            sz=[k for k,m in t.get("sizes",[(1,1)])]
            assert min(sz)==s
            assert all(t['stabilizer']%i==0 for i in sz)
            # Check independently that the transporter maps the two patterns.
            assert sorted(t["witness"][v] for v in t["source"])==t["target"]
            # Repeated orbits of the same size give duplicate columns.
            M=dict(rows=1,columns=len(sz),entries=[[0,i,x] for i,x in enumerate(sz)])
            tag="%d-%d-%d-%02d"%(n,r,b,j)
            a=proof(tag,"smith",dict(matrix=M),folder,review)
            inv=a['certificate']['certificate']['invariants']
            assert inv==[str(t['degree'])] and t['degree']==s
            v=proof(tag,"solve",dict(matrix=M,rhs=[1]),folder,review)
            assert v["replay"] and v["certificate"]["kind"]=="solve"
            counts[s]+=1;totals[s]+=t["orbit"]*block["single_orbit"]
    assert counts=={1:59,2:20,4:5,8:4}
    assert totals=={1:6223080,2:946260,4:53460,8:123120}
    assert len(list(folder.glob("*.json")))==176
    print("counts",sorted(counts.items()))
    print("ordered pairs",sorted(totals.items()))
    print("certificates",176,"replay" if review else "production")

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
