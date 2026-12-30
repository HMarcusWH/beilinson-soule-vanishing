"""Integral pivots for the cubic switch triangle complex in CUBIC-CIRCUITS.

python -X utf8 -IB roadmap/circuit_torsion.py --engine ../RE2-alpha11
Append --out ../circuit-new --solver SOLVER --lean LEAN to replay both
alpha.11 integral decisions. The output directory must be new.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import runpy
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
cubic = runpy.run_path(str(here/"cubic_circuits.py"))


def tables():
    charts, edges = cubic["graph"]()
    cols = cubic["triangles"](charts,edges)
    assert len(set(edges)) == 540 and len(cols) == 1080
    def arrows(t):
        a,b,c = t
        return (a,b), (b,c), (a,c)
    faces = [tuple(sorted(set.union(*(set(e) for e in f)))) for f in cols]
    for f, t in zip(cols, faces, strict=True):
        a,b,c = arrows(t)
        assert f == {a:1,b:1,c:-1}
    tree = [(0,i) for i in range(1,28)] + [(1,i) for i in range(28,36)] + [(2,i) for i in range(36,40)]
    seeds = [(1,5),(1,11),(1,13),(2,14),(2,28),(4,14),(10,14)]
    # At each restart add just one of these seed edges. Record a face
    # precisely when it determines the last of its three edges.
    used = {(0,i) for i in range(1,28)}
    steps = []
    def close():
        while True:
            n = len(used)
            for t in faces:
                missing = set(arrows(t)) - used
                if len(missing)==1:
                    e, = missing
                    used.add(e)
                    steps.append((e,t))
            if n==len(used):
                return
    close()
    for e in tree[27:]+seeds:
        assert e not in used
        used.add(e)
        close()
    assert len(steps)==494 and used==set(edges)
    E = tree+seeds+[e for e,t in steps]
    ind = {e:i for i,e in enumerate(E)}
    def ids(t):
        return tuple(ind[e] for e in arrows(t))
    A = [ids(t) for e,t in steps]
    V = [[int(i==39+j) for j in range(7)] for i in range(46)]
    for a,b,c in A:
        k = len(V)
        assert max(a,b,c)==k
        V.append([0]*7)
        V[k] = [(1 if c==k else -1)*(r+s-u) for r,s,u in zip(V[a],V[b],V[c],strict=True)]
    def error(t):
        a,b,c = t
        return tuple(r+s-u for r,s,u in zip(V[a],V[b],V[c],strict=True))
    for j in range(7):
        A.append(next(t for t in map(ids,faces) if error(t)==tuple(2*int(j==h) for h in range(7))))
    retained = set(A)
    assert len(retained)==501
    A.extend(t for t in map(ids,faces) if t not in retained)
    assert len(set(A))==len(A)==1080
    for i,t in enumerate(A):
        assert all(w%2==0 for w in error(t))
        if i<494:
            assert not any(error(t))
    # Compare data as integers. The decoder and all arithmetic implications
    # used by the theorem are proved inside Lean.
    def pack(rows,width):
        acc = 0
        for row in reversed(rows):
            for d in reversed(row):
                assert 0<=d<2**width
                acc = (acc<<width)+d
        return hex(acc)
    src = (here.parent/"lean"/"BeilinsonSoule"/"CircuitTable.lean").read_text(encoding="utf-8")
    for name,value in [("endpoints",pack(E,6)), ("faces",pack(A,10)),
                       ("transport",pack([[v+3 for v in r] for r in V],4))]:
        assert f"def {name} : Nat := {value}\n" in src
    r = [error(t) for t in A]
    return E,A,V,r


def eliminate(A, b):
    """Eliminate all non-seed chords. Retain the actual combination used."""
    v = list(b)
    ans = [0]*len(A)
    for k in range(539,45,-1):
        a,c,d = A[k-46]
        assert k==max(a,c,d)
        w = (-1 if k==d else 1)*v[k]
        ans[k-46] += w
        v[a] -= w
        v[c] -= w
        v[d] += w
        assert not v[k]
    return v,ans


def cycle(E,e):
    a,b = E[e]
    v = [0]*len(E)
    v[e] = 1
    for i,s in [(a,1),(b,-1)]:
        while i:
            v[i-1] += s
            i = E[i-1][0]
    return v


def expand(E,A,b,weights):
    remaining = list(b)
    for (a,c,d),w in zip(A[494:501],weights,strict=True):
        remaining[a] -= w
        remaining[c] -= w
        remaining[d] += w
    v,ans = eliminate(A,remaining)
    assert not any(v)
    ans[494:501] = weights
    out = [0]*len(E)
    for (a,c,d),w in zip(A,ans,strict=True):
        out[a] += w
        out[c] += w
        out[d] -= w
    assert out==b
    return ans

def native(E,A,R,engine,solver,lean,out):
    sys.path.insert(0,str(here))
    import alpha11_panels as tools
    out.mkdir(exist_ok=False, parents=True)
    cli = engine/"companions/discovery/composition.py"
    # The seven pivot rows form a basis for the image lattice. The
    # elimination check below restores the other 494 coefficients.
    target = [1,-1,3,-2,1,-1,2]
    base = [sum(w*q for w,q in zip(target,col,strict=True))
            for col in zip(*(cycle(E,e) for e in range(39,46)),strict=True)]
    assert eliminate(A,base)[0][39:46]==target
    for scale in (1,2):
        tag = f"times{scale}"
        req = out/(tag+".request.json")
        obj = json.loads((engine/"companions/solver/examples/composition/joint_tensor_lift.json").read_bytes())
        prob = obj["objects"]["problem"]
        prob.update(ring="Z",left=[dict(id="orientation",degree=1,order="0")],
                right=[dict(id=f"face{j}",degree=1,order="0") for j in range(494,501)])
        panels = []
        for i,k in enumerate(target):
            sign = (-1)**i
            panels.append(dict(id=f"chord{i}",order="LR" if sign==1 else "RL",
                coefficients=[str(sign*r[i]) for r in R[494:501]],rhs=str(k*scale),modulus="0"))
        prob["panels"] = panels
        tools.save(req,obj)
        receipt = tools.invoke(cli,"solve",req,lean,["--solver",solver,"--out",out/tag])
        proof = out/tag/"proof.json"
        assert receipt["formal"] and receipt["objective_met"]==(scale==2)
        assert tools.invoke(cli,"check",req,lean,["--proof",proof])==receipt
        tools.save(out/(tag+".receipt.json"),receipt)
        ans = receipt["conclusion"]["decision"]
        print(tag,ans,flush=True)
        if scale==2:
            weights = list(map(int,ans["numerators"]))
            assert weights==target
            b = [2*v for v in base]
            full = expand(E,A,b,weights)
            tools.save(out/"twice.expanded.json",dict(cycle=base,faces=full))
            print("full support",sum(w!=0 for w in full),flush=True)
        panels[1]["order"]="LR"
        changed = out/(tag+".mutation.json")
        tools.save(changed,obj)
        tools.invoke(cli,"check",changed,lean,["--proof",proof],require_success=False)
    print("orientation changes rejected")


def run(engine,solver,lean,out):
    E,A,V,R = tables()
    shape = cubic["check"](cubic["SF"]["engine"](engine))
    assert shape == (40,540,1080)
    print("tree",39,"seeds",7,"pivots",494,"witness rows",7,"even rows",len(R),flush=True)
    costs = []
    for e in range(39,540):
        g = cycle(E,e)
        u,_ = eliminate(A,g)
        assert u[:39]==[0]*39 or any(u[39:46])
        assert u[39:46]==V[e] and not any(u[46:])
        f = expand(E,A,[2*v for v in g],V[e])
        costs.append(sum(abs(w) for w in f))
    print("doubled circuits",len(costs),"max l1",max(costs),"total l1",sum(costs),flush=True)
    # A sign error invisible modulo two must fail at the integer stage.
    bad = [int(e==0) for e in range(7)]
    try:
        expand(E,A,[2*v for v in cycle(E,39)],[-w for w in bad])
    except AssertionError:
        pass
    else:
        raise AssertionError("incorrect sign accepted")
    print("integral sign change rejected")
    if out:
        native(E,A,R,engine.resolve(),solver.resolve(),lean.resolve(),out.resolve())


if __name__=="__main__":
    opts=ArgumentParser(description=__doc__)
    opts.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    for name in ("solver","lean","out"):
        opts.add_argument("--"+name,type=Path)
    p=opts.parse_args()
    if any([p.out,p.solver,p.lean]) and not all([p.out,p.solver,p.lean]):
        opts.error("--out, --solver, --lean must be supplied together")
    run(p.engine,p.solver,p.lean,p.out)
