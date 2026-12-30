"""Translate the full signed five-pencil test to Encabulator alpha.11.

python -X utf8 -IB roadmap/alpha11_panels.py
python -X utf8 -IB roadmap/alpha11_panels.py --engine ../RE2-alpha11 --out ../alpha11-pencils --solver PATH --lean PATH

Eliminate every private marking equation, collect repeated signed rows, and
pass the remaining simultaneous problem to the release's joint lift rule.
The checker and an independent expansion recover the original coordinates.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from pathlib import Path
import json
import runpy
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

folder = Path(__file__).resolve().parent
M = runpy.run_path(str(folder/"mixed_lifts.py"))


def equations():
    raw = M["C"]["example"]()
    I, odd, flip = M["I"], M["ODD"], M["flip"]
    sharp, B, image = M["sharp"], M["B"], M["image"]
    def mark(t, i, ch=False):
        return M["marked"](raw, t, i, ch)
    singles = [t for t in odd if t.bit_count()==1]
    cones = {(t,i): (-1)**i for t in singles for i in I if flip(t,i)}
    f = {mark(t,i,True):sign for (t,i),sign in cones.items()}
    goal = {k:-v for k,v in image(sharp,f).items()}
    C = {f"C{t}.{i}":{mark(t,i):1,mark(t,i,True):-1}
         for t in odd for i in I if flip(t,i)}
    L = {f"L{t}":{mark(t,i):(-1)**i for i in I} for t in odd if t not in singles}
    full = {**C,**L}
    assert all(not image(B,v) for v in full.values())
    A = {k:image(sharp,v) for k,v in full.items()}
    rows = sorted(set(goal).union(*A.values()))
    assert len(rows)==450 and len(goal)==80
    return C,L,A,goal,rows


def normalize(row):
    pivot = next((v for v in row if v),0)
    if not pivot:
        return 0, tuple(row)
    assert abs(pivot)==1
    return pivot, tuple(v*pivot for v in row)


def reduce_pivots(system, omit):
    C,L,A,goal,rows = system
    names = [name for name in L if not (omit and name=="L31")]
    fixed = {}
    private = {}
    for i,k in enumerate(rows):
        cols = [j for j in A if A[j].get(k)]
        if len(cols)==1 and cols[0] in C:
            j = cols[0]
            assert abs(A[j][k])==1
            v = A[j][k]*goal.get(k,0)
            assert fixed.setdefault(j,v) == v
            private.setdefault(j,[]).append(i)
    assert len(fixed)==75 and sum(c!=0 for c in fixed.values())==20
    counts = Counter()
    bindings = []
    for i,k in enumerate(rows):
        row = [A[j].get(k,0) for j in names]
        rhs = goal.get(k,0)-sum(A[j].get(k,0)*v for j,v in fixed.items())
        sign, normal = normalize(row+[rhs])
        bindings.append((i,sign,normal))
        if sign:
            counts[normal] += 1
    eq = sorted(counts)
    index = {v:i for i,v in enumerate(eq)}
    table = [[i,sign,index.get(r)] for i,sign,r in bindings]
    return dict(names=names, fixed=fixed, private=private,
                eq=eq, rows=table, multiplicity=[counts[r] for r in eq])

def condense(b):
    # The 30 equations equating two three-bit masks are differences
    # of their respective forcing equations. Retain all other panels.
    eq = b["eq"]
    n = len(b["names"])
    wanted = []
    for r in eq:
        if sum(x!=0 for x in r[:10]) == 1:
            wanted.append(r)
    assert len(eq)==50 and len(wanted)==20
    comb = []
    for row in eq:
        if row in wanted:
            expr = [(wanted.index(row), 1)]
        else:
            expr = [(j, row[r[:10].index(1)]) for j,r in enumerate(wanted)
                    if r[-1] and row[r[:10].index(1)]]
        assert [sum(c*wanted[j][i] for j,c in expr) for i in range(n+1)] == list(row)
        comb.append(expr)
    b.update(kept=wanted, dependencies=comb)
    return b


def construct(b, engine, ring="Q"):
    request = json.loads((engine/"companions/solver/examples/composition/joint_tensor_lift.json").read_text(
        encoding="utf-8"))
    obj = request["objects"]["problem"]
    labels = b["names"]
    obj["ring"] = ring
    obj["left"] = [dict(id="orientation",degree=1,order="0")]
    obj["right"] = [dict(id=name,degree=1,order="0") for name in labels]
    panels = []
    for r in b["kept"]:
        # Display the comparison with reversed odd tensor factors.
        sign = 1 if r[-1] else -1
        idx = labels[r[:10].index(1)]
        name = ("force_" if r[-1] else "top_")+idx
        panels.append(dict(id=name,order="LR" if sign==1 else "RL",
                           coefficients=[str(v*sign) for v in r[:-1]],rhs=str(r[-1]),modulus="0"))
    obj["panels"] = panels
    return request


def expand(system,b,answer):
    C,L,A,goal,rows = system
    names = b["names"]
    if answer["status"]=="certified":
        assert "L31" in names
        values = {j:Fraction(int(v),int(answer["denominator"]))
                  for j,v in zip(names,answer["numerators"],strict=True)}
        values.update(b["fixed"])
        assert len(values)==86 and sum(x!=0 for x in values.values())==31
        assert M["image"](A.__getitem__,values)==goal
        return dict(primal={k:str(v) for k,v in values.items() if v})
    assert "L31" not in names and answer["status"]=="obstructed"
    sep = answer["separator"]
    assert sep["modulus"]=="0"
    y = [int(x) for x in sep["obstruction"]]
    result = Counter()
    for r,coef in zip(b["kept"],y,strict=True):
        k = b["eq"].index(r)
        i,sign,_ = next(data for data in b["rows"] if data[-1]==k)
        result[i] += coef*sign
    dot = lambda col: sum(c*col.get(rows[i],0) for i,c in result.items())
    for name in C:
        p = b["private"][name][0]
        result[p] -= dot(A[name])*A[name][rows[p]]
    assert all(not dot(A[name]) for name in list(C)+names)
    target = dot(goal)
    assert target and dot(A["L31"])==target
    return dict(dual={str(i):str(Fraction(v,target)) for i,v in result.items() if v})


def save(path,data):
    if path.exists():
        raise FileExistsError(path)
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n",encoding="utf-8")


def decisions(engine,out):
    """Retain the two generated declarations for a second compiler replay."""
    from hashlib import sha256
    render = runpy.run_path(str(engine/"verification/check_composition_lift.py"))["render"]
    code = ["module", "", "public import Init", "",
            "/-! Generated by Encabulator 2.0.0-alpha.11 on the twenty reduced",
            "equations. Reconstitute with roadmap/alpha11_panels.py. Only the",
            "module header, whitespace, namespace and axiom diagnostics change. -/", "",
            "@[expose] public section", ""]
    for tag in ("held","omitted"):
        proof = json.loads((out/tag/"proof.json").read_text(encoding="utf-8"))
        evidence = {n["id"]:n["evidence"] for n in proof["candidate"]["nodes"]}
        source,goal = render(dict(kind="joint_tensor_lift",ring="Q"),evidence)
        assert sha256(source.encode()).hexdigest()==proof["formal_receipt"]["proof_sha256"]
        assert goal==proof["formal_receipt"]["statement"]
        ns = "BeilinsonSoule.Panels."+tag.title()
        decl = source.removeprefix("import Init\n").replace("RE2.Simultaneous",ns)
        decl = decl.replace(" ∧ "," ∧\n    ")
        code.extend([decl.rstrip(),"",f"#print axioms {ns}.decision",""])
    return "\n".join(code)

def invoke(coordinator, action, req, lean, extra, require_success=True):
    cmd = [sys.executable,"-X","utf8","-IB",str(coordinator),action,"--request",str(req),
           "--lean",str(lean),*map(str,extra)]
    proc = subprocess.run(cmd,capture_output=True,encoding="utf-8",timeout=600)
    if require_success:
        if proc.returncode:
            raise RuntimeError(proc.stdout[-1200:]+proc.stderr[-1200:])
        return json.loads(proc.stdout)
    assert proc.returncode and (proc.stderr or proc.stdout)
    return (proc.stderr or proc.stdout).strip().splitlines()[-1][:240]


def run(engine, out, solver, lean):
    sys0 = equations()
    assert len(sys0[-1])==450
    if out:
        out.mkdir(parents=True,exist_ok=False)
    for omit,tag in [(False,"held"),(True,"omitted")]:
        b = condense(reduce_pivots(sys0,omit))
        print(tag, "input rows",len(b["rows"]), "private",sum(map(len,b["private"].values())),
              "distinct",len(b["eq"]), "retained",len(b["kept"]),"variables",len(b["names"]),flush=True)
        if not out:
            continue
        proofdir = out/tag
        q = construct(b,engine)
        req = out/(tag+".request.json")
        save(req,q)
        save(out/(tag+".trace.json"),b)
        cli = engine/"companions/discovery/composition.py"
        plan = subprocess.run([str(solver),"compose-plan","--request",str(req)],check=True,
                              capture_output=True,encoding="utf-8").stdout
        save(out/(tag+".plan.json"),json.loads(plan))
        receipt = invoke(cli,"solve",req,lean,["--solver",solver,"--out",proofdir])
        assert receipt["formal"] and receipt["objective_met"] is not omit
        proof = proofdir/"proof.json"
        assert invoke(cli,"check",req,lean,["--proof",proof])==receipt
        full = expand(sys0,b,receipt["conclusion"]["decision"])
        save(out/(tag+".expanded.json"),full)
        save(out/(tag+".receipt.json"),receipt)
        print(tag,"formal",receipt["formal"],"objective",receipt["objective_met"],
              "expanded",[(k,len(v)) for k,v in full.items()],flush=True)
        wrong = deepcopy(q)
        p = next(p for p in wrong["objects"]["problem"]["panels"] if p["order"]=="RL")
        p["order"]="LR"
        changed = out/(tag+".mutation.json")
        save(changed,wrong)
        result = invoke(cli,"check",changed,lean,["--proof",proof],require_success=False)
        print("changed tensor order rejected",result,flush=True)
    if out:
        src = decisions(engine,out)
        (out/"Panels.lean").write_text(src,encoding="utf-8",newline="\n")
        path = folder.parent/"lean"/"BeilinsonSoule"/"Panels.lean"
        assert path.read_text(encoding="utf-8")==src
    return 450,300,50,20


if __name__=="__main__":
    opts = ArgumentParser(description=__doc__)
    opts.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    for name in ("solver","lean","out"):
        opts.add_argument("--"+name,type=Path)
    p = opts.parse_args()
    if any([p.out,p.solver,p.lean]) and not all([p.out,p.solver,p.lean]):
        opts.error("--out, --solver, --lean must be supplied together")
    run(p.engine,p.out,p.solver,p.lean)
