"""Four rational patches and the limit of triangle splitting.

python -X utf8 -IB roadmap/overlap_flows.py --engine ../RE2-alpha11
Add --solver EXE --lean LEAN --out DIR for native signed lifting checks.
"""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import runpy
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

here=Path(__file__).parent
helper=runpy.run_path(str(here/"split_fillings.py"))


def boundary(cols,v):
    return {r:t for r in set().union(*cols)
            if (t:=sum(c.get(r,0)*b for c,b in zip(cols,v,strict=True)))}


def tetrahedron(rank):
    # Four two-coordinate blocks. Space i omits block i.
    # Work in the ambient wedge coordinates in lexicographic order.
    labels=[]
    columns=[]
    for i,j in combinations(range(4),2):
        for a,b in combinations([a for a in range(8) if a//2 not in (i,j)],2):
            columns.append({(i,a,b):1,(j,a,b):-1})
            labels.append((i,j,a,b))
    triangles=[]
    for i,j,k in combinations(range(4),3):
        m=6-i-j-k
        a,b=2*m,2*m+1
        t={labels.index((i,j,a,b)):1,labels.index((i,k,a,b)):-1,labels.index((j,k,a,b)):1}
        assert not boundary(columns,[t.get(r,0) for r in range(len(columns))])
        triangles.append(t)
    assert (len(columns),rank(columns),rank(triangles))==(36,32,4)
    goal=boundary(triangles,[1,-3,7,-5])
    print("four blocks: 36 edge coordinates, divergence rank 32, triangle rank 4",flush=True)
    return triangles,sorted(set().union(*triangles)),goal


def orientation(seq):
    assert set(seq)==set(range(4))
    return (-1)**sum(a>b for a,b in combinations(seq,2))


def walls(rank,n):
    # Normals e0,...,e3,-(e0+...+e3). Every triple is independent.
    N=[[int(i==j) for j in range(4)] for i in range(4)]+[[-1]*4]
    for I in combinations(range(n),3):
        assert rank([{a:v for a,v in enumerate(N[i]) if v} for i in I])==3
    assert rank([dict(enumerate(t)) for t in N[:n]])==4
    cols=[]
    for i,j in combinations(range(n),2):
        col={}
        for a,b in combinations(range(4),2):
            u,v=sorted(set(range(4))-{a,b})
            z=orientation([a,b,u,v])*(N[i][u]*N[j][v]-N[i][v]*N[j][u])
            if z:
                col[i,a,b]=z
                col[j,a,b]=-z
        assert col
        for L in (N[i],N[j]):
            for b in range(4):
                assert sum(L[a]*(col.get((i,a,b),0)-col.get((i,b,a),0)) for a in range(4))==0
        cols.append(col)
    assert rank(cols)==len(cols)-(n==5)
    assert bool(boundary(cols,[1]*len(cols)))==(n==4)
    rows=sorted(set().union(*cols))
    print("walls",n,"edges",len(cols),"divergence",rank(cols),"triangle rank 0",flush=True)
    cols[0][(-1,-1,-1)]=1
    assert rank(cols)==len(cols)
    return cols,rows+[(-1,-1,-1)],{(-1,-1,-1):1}

def native(engine,solver,lean,out,tag,data,expected):
    sys.path.insert(0,str(here))
    import alpha11_panels as tools
    cli=engine/"companions/discovery/composition.py"
    cols,rows,goal=data
    assert len(rows)==len(set(rows)) and all(set(c)<=set(rows) for c in cols)
    obj=json.loads((engine/"companions/solver/examples/composition/joint_tensor_lift.json").read_bytes())
    prob=obj["objects"]["problem"]
    prob.update(ring="Q",left=[dict(id="orientation",degree=1,order="0")],
                right=[dict(id=f"x{i}",degree=1,order="0") for i in range(len(cols))])
    panels=[]
    for i,k in enumerate(rows):
        s=(-1)**i
        panels.append(dict(id=f"row{i}",order="LR" if s==1 else "RL",
            coefficients=[str(s*c.get(k,0)) for c in cols],rhs=str(goal.get(k,0)),modulus="0"))
    prob["panels"]=panels
    req=out/(tag+".request.json")
    tools.save(req,obj)
    receipt=tools.invoke(cli,"solve",req,lean,["--solver",solver,"--out",out/tag])
    proof=out/tag/"proof.json"
    assert receipt["formal"] and receipt["objective_met"]==(expected is not None)
    assert tools.invoke(cli,"check",req,lean,["--proof",proof])==receipt
    tools.save(out/(tag+".receipt.json"),receipt)
    ans=receipt["conclusion"]["decision"]
    if expected is not None:
        w=[Fraction(int(x),int(ans["denominator"])) for x in ans["numerators"]]
        assert w==expected and boundary(cols,w)==goal
        j=next(i for i,k in enumerate(rows) if k in goal)
        panels[j]["order"]="RL" if j%2==0 else "LR"
    else:
        d=ans["separator"]
        assert d["modulus"]=="0"
        y=dict(zip(rows,map(int,d["obstruction"]),strict=True))
        assert not any(sum(a*y[j] for j,a in c.items()) for c in cols)
        assert sum(a*y[j] for j,a in goal.items())
        panels[-1]["rhs"]="0"
    print(tag,ans,flush=True)
    changed=out/(tag+".mutation.json")
    tools.save(changed,obj)
    tools.invoke(cli,"check",changed,lean,["--proof",proof],require_success=False)
    print(tag,"mutation rejected",flush=True)


def run(engine,solver,lean,out):
    rank=helper["engine"](engine)["rank"]
    t=tetrahedron(rank)
    a=walls(rank,4)
    b=walls(rank,5)
    if out:
        out.mkdir(exist_ok=False,parents=True)
        for tag,test,goal in [("tetra",t,[1,-3,7,-5]),("pin4",a,None),("pin5",b,[1]*10)]:
            native(engine.resolve(),solver.resolve(),lean.resolve(),out.resolve(),tag,test,goal)


if __name__=="__main__":
    opts=ArgumentParser(description=__doc__)
    opts.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    for name in ("solver","lean","out"):
        opts.add_argument("--"+name,type=Path)
    p=opts.parse_args()
    if any([p.out,p.solver,p.lean]) and not all([p.out,p.solver,p.lean]):
        opts.error("--out, --solver, --lean must be supplied together")
    run(p.engine,p.solver,p.lean,p.out)
