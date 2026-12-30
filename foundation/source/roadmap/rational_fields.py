"""Exact filtered example, orbit coefficients and elliptic orders.

python -X utf8 -IB roadmap/rational_fields.py --engine ../RE2-alpha11
Add --solver PATH --out FRESH for the filtered map certificates.
"""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path
import json
import runpy
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def diagram(n, page):
    # Source a,b,k,w,v with da=w+v, db=2w-v.  k is permanent.
    # Projection kills a and identifies w with -v, so db'=-3v.
    # Negate total degree and column for the decreasing filtration.
    def cols(nrow, rows):
        return [[str(row.get(j,0)) for j in range(nrow)] for row in rows]
    def cochain(size, rows):
        return dict(grading="cochain", degrees=[-n-2]*3+[-n-1]*(size-3)
                    if size==5 else [-n-2,-n-2,-n-1], d=cols(size,rows))
    return dict(kind="spectral.page", method="filtered_lifts",
                format="encabulator/solver-goal-v1", ring="Q",
                complex=cochain(5, [{3:1,4:1},{3:2,4:-1},{},{},{}]),
                filtration=[-n-2]*3+[-n,-1], page=page,
                target=dict(complex=cochain(3, [{2:-3},{},{}]),
                            filtration=[-n-2,-n-2,-1]),
                map=cols(3,[{},{0:1},{1:1},{2:-1},{2:1}]))


def execute(engine, out, solver):
    out.mkdir(exist_ok=False)
    sys.path.insert(0,str(engine/"verification"))
    import check_solver_homological as replay
    catalogue=json.loads((engine/"companions/solver/data/catalogue.json").read_bytes())
    scope={v["id"]:v["scope"] for v in catalogue["routes"]}
    for n,page in [(4,r) for r in range(1,7)]+[(7,8),(14,15)]:
        g=diagram(n,page)
        request=dict(goal=g,mode="auto",objective=dict(scope=scope[g["method"]],
                     conclusion={"type":g["method"]},allowed_assumptions=[]),
                     limits=dict(construct_work=100000000,replay_work=100000000,
                                 max_bits=1024,max_attempts=1))
        tag=f'n{n}-d{page}'
        req=out/(tag+".request.json")
        req.write_text(json.dumps(request,sort_keys=True,indent=2)+"\n",encoding="utf-8")
        rec=subprocess.run([str(solver),"solve","--request",str(req)],
                           capture_output=True,encoding="utf-8",timeout=300)
        if rec.returncode:
            raise RuntimeError((rec.stdout+rec.stderr)[-900:])
        answer=json.loads(rec.stdout)
        (out/(tag+".reply.json")).write_text(json.dumps(answer,indent=2)+"\n",encoding="utf-8")
        result=answer["evidence"]["result"]
        replay.check(g,result)
        p=result["proof"]
        t=result["conclusion"]
        rank0=int(page in (2,n+1))
        dim0=5 if page<=2 else (3 if page<=n+1 else 1)
        assert [t[k] for k in ("dimension","d_rank","next_dimension")]==[dim0,rank0,dim0-2*rank0]
        if page>2:
            rank=runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))["engine"](engine)["rank"]
            for name,size in [("page",dim0),("next",dim0-2*rank0)]:
                comparison=p["comparison"][name]
                assert rank([{i:Q(v) for i,v in enumerate(col) if Q(v)}
                             for col in comparison])==len(comparison)==size
        print("pages",n,page,dim0,rank0,dim0-2*rank0,p["source"]["d"] if page==n+1 else "",flush=True)
        wrong=deepcopy(g)
        wrong["map"][3][2]="1"
        try:
            replay.check(wrong,result)
        except (ValueError, AssertionError, ArithmeticError):
            pass
        else:
            raise AssertionError("incorrect projection accepted")


def mobius(rank, count):
    # Free six-point orbits under the anharmonic group. A function
    # (x-p_i) composed with g^-1 has a simple zero at g(p_i).
    # All its poles are in {0,1,infinity}. Work in a regular module
    # with vectors e_1-e_h, h nonidentity.
    def points(x):
        return [x,1-x,1/x,1/(1-x),(x-1)/x,x/(x-1)]
    values=[points(Q(i+3)) for i in range(count)]
    assert len(set(sum(values,[])))==6*count
    table=[[values[0].index(points(x)[g]) for x in values[0]] for g in range(6)]
    for v in values:
        assert all(points(v[h])[g]==v[table[g][h]] for g in range(6) for h in range(6))
    columns=[]
    for i,orbit in enumerate(values):
        for h in range(1,6):
            w={(x,g):1 for g,x in enumerate(orbit)}
            w.update({(x,table[g][h]):-1 for g,x in enumerate(orbit)})
            for l in range(6):
                assert {(points(x)[l],table[l][r]):c for (x,r),c in w.items()}==w
            assert {r:c for (x,r),c in w.items() if x==orbit[0]}=={0:1,h:-1}
            columns.append(w)
    r=rank(columns)
    assert r==5*count
    print("S3",6*count,"points",len(columns),"columns",r,"independent",flush=True)


def elliptic(rank, count):
    # Use the curve y^2=x^3-x+1 and points (i,±sqrt(i^3-i+1)).
    # The zero of y-y_i is simple at the plus point since f'(i)
    # and y_i are nonzero. Its conjugate has the opposite choice.
    t=list(range(2,count+2))
    r=[x**3-x+1 for x in t]
    assert all(3*x*x-1 for x in t) and all(r) and len(set(r))==count
    columns=[{(i,1):1,(i,-1):-1} for i in range(count)]
    assert rank(columns)==count
    assert all({(i,-s):-c for (i,s),c in w.items()}==w for w in columns)
    assert all({(i,-s):c for (i,s),c in w.items()}!=w for w in columns)
    print("elliptic",2*count,"points",count,"independent anti-invariant units")


if __name__ == "__main__":
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    cli.add_argument("--solver",type=Path)
    cli.add_argument("--out",type=Path)
    p=cli.parse_args()
    if bool(p.out)!=bool(p.solver):
        cli.error("--out and --solver must be supplied together")
    helper=runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))
    rank=helper["engine"](p.engine)["rank"]
    mobius(rank,16)
    elliptic(rank,32)
    if p.out:
        execute(p.engine,p.out,p.solver)
