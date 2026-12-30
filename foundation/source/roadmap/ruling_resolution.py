"""Audit the middle two maps of the ruling resolution on complete plane sets.

The first script verifies the two-mark boundary of the pentad columns.
Here we factor that boundary through the individual cycle spaces and
check exactness at the global rows. No elliptic function evaluation.
"""
from pathlib import Path
from itertools import combinations
from argparse import ArgumentParser
import os
import sys
import json

if not __debug__:
    raise RuntimeError("Enable assertions")

sys.path.insert(0,str(Path(__file__).resolve().parent))
import plane_switches as P


def check(n,folder,review):
    m,_,_=P.planes(n)
    names,pts,pairs,col,rho,rows,T,faces=P.chart(m,set())
    vertices=sorted(set(x for a in pts.values() for x in a))
    edges=sorted(set(pair for j,pair in rows))
    ix={e:i for i,e in enumerate(edges)}
    r={a:i for i,a in enumerate(vertices)}
    d=[{r[a]:-1,r[b]:1} for a,b in edges]
    basis=[]
    anchors={}
    lift=[]
    lam=[]
    for i,b in enumerate(names):
        a,*rest=sorted(pts[b])
        anchors[i]=a
        for x,y in combinations(rest,2):
            basis.append((i,(x,y)))
            c={(i,(x,y)):1,(i,(a,y)):-1,(i,(a,x)):1}
            lift.append(c)
            lam.append({ix[e]:t for (_,e),t in c.items()})
            assert not P.apply(d,lam[-1])
    bx={t:j for j,t in enumerate(basis)}
    jmat=[]
    for c in rho:
        w={bx[k]:t for k,t in c.items() if k in bx}
        assert P.apply(lift,w)==c and not P.apply(lam,w)
        jmat.append(w)
    assert all(not P.apply(jmat,t) for t in T)
    dims=[len(vertices),len(edges),len(lam),len(rho),len(T)]
    ranks=[P.rmod2(x) for x in (d,lam,jmat,T)]
    assert ranks[0]==dims[0]-1
    assert all(ranks[i]+ranks[i+1]==dims[i+1] for i in range(3))
    print("rulings",n,"sizes",dims,"ranks",ranks,flush=True)
    if n==7:
        return
    path=folder/("rulings-%s.json"%n)
    prior=json.loads(path.read_bytes()) if review else {}
    mat=(d,lam,jmat)
    doc=dict(vertices=vertices,edges=edges,basis=basis,models=names,anchors=anchors)
    for i,key in enumerate(["global","planes"]):
        q=P.data(mat[i],list(range(dims[i])),mat[i+1])
        cert=P.receipt(q,"gap",prior.get(key))
        assert cert["replay"]["gap"]==0
        doc[key]=cert
    blob=json.dumps(doc,sort_keys=True,separators=(",",":")).encode()
    if review:
        assert blob==path.read_bytes()
    else:
        path.write_bytes(blob)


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
    for n in (4,5,6,7):
        check(n,args.out,args.replay)
    print("complete","review" if args.replay else "solve")
