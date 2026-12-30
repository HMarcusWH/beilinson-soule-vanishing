"""Finite chain checks for the moment tests and virtual characters.

python -X utf8 -IB roadmap/virtual_characters.py --engine ../RE2-alpha11
Add --solver PATH --out FRESH to run the bounded operation and page checks.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from itertools import product, combinations, combinations_with_replacement
from math import factorial, prod, comb
from pathlib import Path
import json
import runpy
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def top_action(arity, page):
    # Ordered basis z,u,z*z,z*u with |z|=2, |u|=1 before reindexing.
    # Work in the nonunital quotient by words of length three. Cohomological
    # grading and decreasing filtration negate total degrees and label counts.
    d = [[0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 2], [0, 0, 0, 0]]
    def vec(i):
        return [str(int(i == j)) for j in range(4)]
    cap = 5-arity
    ops = []
    for r in range(2, arity+1):
        table = []
        for args in product(range(4), repeat=r):
            slot = -1
            if args == (0,0):
                slot = 2
            if args in [(0,1),(1,0)]:
                slot = 3
            table.append(vec(slot))
        ops.append(table if r == 2 else [])
        for k in range(1,cap+1):
            ops.extend([[]]*(factorial(r)-1)**k)
    return dict(kind="operad.action",method="bounded_barratt_eccles",
                format="encabulator/solver-goal-v1",ring="Q",
                complex=dict(grading="cochain",degrees=[-2,-1,-4,-3],
                             d=[list(map(str,row)) for row in d]),
                filtration=[-2,0,-4,-2],arity=arity,degree=cap,operations=ops,page=page)


def execute(engine, out, solver):
    out.mkdir(exist_ok=False)
    sys.path.insert(0,str(engine/"verification"))
    import check_solver_homological as replay
    catalogue=json.loads((engine/"companions/solver/data/catalogue.json").read_bytes())
    scope={v["id"]:v["scope"] for v in catalogue["routes"]}
    for arity,page in [(2,1),(3,2),(4,3)]:
        g=top_action(arity,page)
        request=dict(goal=g,mode="auto",objective=dict(scope=scope[g["method"]],
                     conclusion={"type":g["method"]},allowed_assumptions=[]),
                     limits=dict(construct_work=100000000,replay_work=100000000,
                                 max_bits=1024,max_attempts=1))
        tag="page"+str(page)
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
        f=p["page_product"]["page"]
        assert not result["conclusion"]["unrestricted"]
        print("W70",arity,g["degree"],p["cells"],p["differential_checks"],
              p["composition_checks"],page,f["d"],flush=True)
        assert len(f["d"])==(0 if page==3 else 4)
        assert sorted(int(c) for col in f["d"] for c in col if int(c))==([1,2] if page==2 else [])
        wrong=deepcopy(g)
        wrong["complex"]["d"][2][3]="1"
        try:
            replay.check(wrong,result)
        except (ValueError, AssertionError):
            pass
        else:
            raise AssertionError("Corrupt coefficient was accepted")

def koszul(rank,variables,weight):
    letters=range(variables)
    def basis(p):
        return list(product(combinations(letters,p),
                    combinations_with_replacement(letters,weight-p)))
    prev={}
    rows=[]
    for p in range(min(weight,variables)+1):
        block=basis(p)
        d={}
        for w,m in block:
            col={(w[:i]+w[i+1:],tuple(sorted(m+(a,)))):(-1)**i
                 for i,a in enumerate(w)}
            d[w,m]=col
            dd=Counter()
            for u,sign in col.items():
                for v,c in prev[u].items():
                    dd[v]+=c*sign
            assert not any(dd.values())
        r=rank(list(d.values())) if p else 0
        if p:
            assert r+rows[-1][1]==rows[-1][0]
        rows.append((len(block),r))
        prev=d
    assert rows[-1][0]==rows[-1][1]
    print("Koszul",variables,weight,rows,flush=True)


def points(rank,r,q):
    # All homogeneous monomials in r variables. Evaluating pure powers
    # at a basis and sums tests the same rank for q = 2.
    mon=list(combinations_with_replacement(range(r),q))
    assert len(mon)==comb(q+r-1,q)
    def col(x):
        return {m:v for m in mon if (v:=prod(x[i] for i in m))}
    if q==2:
        grid=[col(tuple(int(j in m) for j in range(r))) for m in mon]
        assert rank(grid[:-1])==len(mon)-1
    else:
        grid=[col(x) for x in product(range(q+1),repeat=r)]
    assert rank(grid)==len(mon)
    print("coefficients",r,q,len(grid),len(mon),flush=True)


def transport(max_len):
    # Two new letters Y=0, X=1. A third letter stands for any old letter.
    # The transported value changes sign at any old letter and traversal
    # alternates at every letter. A reverse cut uses the terminal vertex.
    for n in range(2,max_len+1,2):
        hit=bad=0
        for w in product(range(3),repeat=n):
            if w.count(2)%2:
                continue
            value=0
            naive=0
            old=0
            for i,j in enumerate(w):
                old+=j==2
                if j==1:
                    value+=2*(-1)**(i+old)
                    naive+=2*(-1)**i
            pair=[k for k in w if k!=2]
            count=pair[::2].count(1)-pair[1::2].count(1)
            assert value==2*count
            hit+=value!=0
            bad+=naive!=value
        if n>2:
            assert bad and hit
        print("transport",n,hit,bad,flush=True)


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
    for r,q in [(2,8),(3,5),(4,3),(8,2)]:
        points(rank,r,q)
    for r,k in [(2,10),(3,9),(4,7),(5,5),(6,4)]:
        koszul(rank,r,k)
    transport(12)
    if p.out:
        execute(p.engine,p.out,p.solver)
