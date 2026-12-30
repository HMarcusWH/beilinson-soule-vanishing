"""Check the signed 450-column separator and the six-coordinate lower bound.

Use the same Encabulator 2.0.0-alpha.11 checkout as alpha11_panels.py.
python -X utf8 -IB roadmap/alpha11_support.py --engine ../RE2-alpha11 --bundle ../alpha11-pencils
"""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction
from math import comb
from pathlib import Path
import json
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")

folder = Path(__file__).resolve().parent
panels = runpy.run_path(str(folder/"alpha11_panels.py"))
M = panels["M"]


def cuts(system):
    C,L,A,goal,rows = system
    # Group the signed change columns according to the even mask and
    # which side of that mask the adjacent odd mask lies on.
    private = set()
    for k in rows:
        names = [j for j in A if A[j].get(k)]
        if len(names)==1 and names[0] in C:
            private.add(k)
    pots,cut,combos = {},{},{}
    for w in (2,4):
        for side in (-1,1):
            combo = {f"C{t}.{i}":(-1)**i for t in M["ODD"] for i in M["I"]
                     if t.bit_count()==w+side and M["flip"](t,i).bit_count()==w}
            ac = M["image"](A.__getitem__,combo)
            pots[w,side] = {k:-side*v for k,v in ac.items() if k in private}
            r = {k:side*v for k,v in ac.items() if k not in private}
            assert cut.setdefault(w,r)==r
            combos[w,side] = combo
    # The five row differences are signed sums of the original 85 equations.
    buckets = [pots[2,-1],cut[2],pots[2,1],pots[4,-1],cut[4],pots[4,1]]
    assert buckets[0]==goal
    assert list(map(len,buckets))==[80,60,120,80,20,20]
    assert len(set().union(*buckets))==sum(map(len,buckets))
    assert {abs(x) for r in buckets for x in r.values()} == {1}
    middle = {j:1 for j in L if j!="L31"}
    cs = [combos[2,-1],combos[2,1],middle,combos[4,-1],combos[4,1]]
    edges = [(0,1),(1,2),(1,4),(3,4),(4,5)]
    for coeff,(a,b) in zip(cs,edges,strict=True):
        assert M["image"](A.__getitem__,coeff)==M["lin"]([(1,buckets[a]),(-1,buckets[b])])
    table = [{rows.index(k):v for k,v in d.items()} for d in buckets]
    return table,cs,edges


def goal_doc(n,conditions,target,labels):
    return dict(matrix=dict(rows=len(conditions),columns=n,entries=[
                    [i,j,str(c)] for i,eq in enumerate(conditions) for j,c in sorted(eq.items()) if c]),
                labels=labels,target=[str(target.get(i,0)) for i in range(n)],max_visits=31)


def case(check,goal,point):
    linear = check["v"].load("check_linear")
    question = dict(format="encabulator/linked-question-v2",journey="J07",
                    goals=dict(support=goal),max_evidence_bytes=2**21,requested_link="lp_to_support")
    program = check["support_program"](goal)
    A = linear.Matrix(program["constraints"])
    n = len(goal["labels"])
    x = [max(Fraction(),s*point.get(j,Fraction())) for s in (1,-1) for j in range(n)]
    rhs = linear.vector(program["rhs"],A.rows)
    cost = linear.vector(program["objective"],A.columns)
    assert A.apply(x)==rhs and not any(cost)
    sparse = linear.sparse_text
    lp = dict(format="encabulator/linear-certificate-v1",kind="lp",matrix_sha256=A.digest(),
              rhs_sha256=linear.sha256(sparse(rhs)),objective_sha256=linear.sha256(sparse(cost)),
              certificate=dict(kind="optimal",primal=sparse(x),dual=[],value="0"))
    # The uncompressed portable export exceeds proof-v1's 131072 nodes.
    # Replay every original coordinate through the signed LP adapter.
    if n==450:
        result = check["replay"]("lp",program,lp,{},None)
        assert result["claim"]["status"]=="optimal"
        print("sparse LP", A.rows,A.columns,"status",result["claim"]["status"])
        return program,lp,result
    values = list(map(str,x))
    dense = [["0"]*A.columns for _ in range(A.rows)]
    for i,j,c in A.entries:
        dense[i][j] = str(c)
    problem = dict(objective=program["objective"],constraints=dense,rhs=program["rhs"])
    export = dict(format="riemann-encabulator/proof-v1",
                  statement=dict(type="linearProgramOptimal",problem=problem,point=values,value="0"),
                  conclusion="certificate",
                  steps=[dict(id="problem",rule="linearProgramProblem",premises=[],witness=problem),
                         dict(id="certificate",rule="linearProgramCertificate",premises=["problem"],
                              witness=dict(kind="optimal",primal=values,dual=["0"]*A.rows))])
    evidence = dict(lp=lp,export=export,labels=list(goal["labels"]))
    prefix = check["review"](question,evidence)
    assert prefix["pending"]==["remaining_support_exclusions"]
    assert prefix["conclusion"]["witness"]==[[j,str(c)] for j,c in sorted(point.items()) if c]
    print("J07",A.rows,A.columns,"signed support",len(prefix["conclusion"]["witness"]),"pending",prefix["pending"])
    return question,evidence,prefix

def run(engine,bundle,out=None):
    check = runpy.run_path(str(engine/"verification/check_linked_workflow.py"))
    system = panels["equations"]()
    C,L,A,goal,rows = system
    org = json.loads((bundle/"omitted.expanded.json").read_text(encoding="utf-8"))["dual"]
    point = {int(i):Fraction(c) for i,c in org.items()}
    assert len(point)==6
    table,cs,edges = cuts(system)
    labels = [f"marked_{j}" for j in range(len(rows))]
    idx = {k:i for i,k in enumerate(rows)}
    conditions = [{idx[k]:x for k,x in col.items()} for j,col in A.items() if j!="L31"]
    assert len(conditions)==85
    q0,e0,r0 = case(check,goal_doc(450,conditions,{idx[k]:v for k,v in goal.items()},labels),point)
    # Identify repeated signed columns of the augmented matrix. Any
    # compressed solution lifts by using one representative per column.
    cols,convert,collapsed = {},[],{}
    for k in range(450):
        sign,t = panels["normalize"]([row.get(k,0) for row in conditions]+[goal.get(rows[k],0)])
        h = cols.setdefault(t,len(cols))
        convert.append([h,sign])
        if k in point:
            collapsed[h] = collapsed.get(h,0) + sign*point[k]
    assert len(cols)==225 and len(collapsed)==6
    D = [{k:col[i] for col,k in cols.items() if col[i]} for i in range(86)]
    # Proof-v1's canonical wire bound is smaller than the full dense
    # export, so check contiguous blocks on exactly the same primal.
    blocks = []
    for lo,hi in [(0,30),(30,60),(60,85)]:
        q1,e1,r1 = case(check,goal_doc(225,D[lo:hi],D[-1],
                                       [f"class_{j}" for j in range(225)]),collapsed)
        blocks.extend([(f"collapsed-{lo}-{hi}",dict(question=q1,proof=e1)),
                       (f"collapsed-{lo}-{hi}-review",r1)])
    proj = {i:sum(v*point.get(k,0) for k,v in r.items()) for i,r in enumerate(table)}
    assert list(proj.values())==[1]*6
    g = goal_doc(6,[{j:1,k:-1} for j,k in edges],{0:1},
                 ["low2","cross2","high2","low4","cross4","high4"])
    q,e,r = case(check,g,proj)
    e["exclusion"] = dict(format="encabulator/support-exclusion-v1",through_size=5,
                          levels=[dict(size=i,eligible=comb(5,i-1),span_exceptions=[]) for i in range(1,6)])
    final = check["review"](q,e,prefix=r)
    assert final["conclusion"]["minimum_proved"] and not final["pending"]
    print("J07 cut projection",final["conclusion"]["exclusion"])
    for mode in ("label","lower_count","primal"):
        bad = deepcopy(e)
        if mode=="label":
            bad["labels"].reverse()
        elif mode=="lower_count":
            bad["exclusion"]["levels"][2]["eligible"] -= 1
        else:
            bad["lp"]["certificate"]["primal"].pop()
        try:
            check["review"](q,bad)
        except Exception as exc:
            print("rejected",mode,str(exc)[:155])
        else:
            raise AssertionError("corruption accepted")
    if out:
        out.mkdir(exist_ok=False,parents=True)
        for tag,d in [("projection",dict(buckets=table,combinations=cs,edges=edges,convert=convert)),
                      ("original",dict(program=q0,lp=e0)),("original-review",r0),
                      *blocks,
                      ("projected",dict(question=q,proof=e)),("projected-review",final)]:
            (out/(tag+".json")).write_text(json.dumps(d,sort_keys=True,separators=(",",":"))+"\n",encoding="utf-8")
    return 85,450,6


if __name__=="__main__":
    opts = ArgumentParser(description=__doc__)
    opts.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    opts.add_argument("--bundle",type=Path,default=Path("../alpha11-pencils"))
    opts.add_argument("--out",type=Path)
    p = opts.parse_args()
    run(p.engine,p.bundle,p.out)
