"""Reduce the closed-switch exceptional correction by signed symmetries.

python -X utf8 -IB roadmap/closed_panels.py
python -X utf8 -IB roadmap/closed_panels.py --engine ../RE2-alpha11 --out ../alpha11-closed --solver PATH --lean PATH

Also verifies both integral denominator bounds on the full rows by summation.
See CLOSED-SWITCHES.md and SWITCH-PANELS.md for the two different scopes.
"""
from argparse import ArgumentParser
from pathlib import Path
from collections import Counter
import json
import sys
import hashlib

if not __debug__:
    raise RuntimeError("Enable assertions")

folder=Path(__file__).parent.resolve()
sys.path.insert(0,str(folder))
import closed_switches as cs
import alpha11_panels as joint
peak=cs.peak


def decorate():
    reasons,scores=cs.tests()
    R,B=peak.inputs()
    for j in sorted(reasons):
        if scores[j]==0:
            R.append([int(k==j) for k in range(540)])
            B.append(0)
    _,index,_=peak.coordinates(peak.orbit())
    reps={k:(q,x) for (q,x),(k,s) in index.items() if s==1}
    base=R[B.index(1) if 1 in B else B.index(-1)].index(1)
    actions=[]
    for p in [(1,0,2,3,4,5),(2,3,0,1,4,5),(0,1,4,5,2,3),None]:
        def T(l):
            if p is not None:
                return peak.Label(l[i] for i in p)
            assert sum(l)%3==0
            return peak.Label(i-sum(l)//3 for i in l)
        act={}
        for i,(q,x) in reps.items():
            f,s=peak.canonical([[T(l) for l in r] for r in q],[T(l) for l in x])
            j,k=index[f]
            assert scores[i]==scores[j]
            act[i]=j,s*k
        assert act[base][0]==base
        actions.append({i:(j,s*act[base][1]) for i,(j,s) in act.items()})
    done=set()
    orbits=[]
    assignment={}
    for i in range(540):
        if i in done:
            continue
        v={i:1}
        queue=[i]
        zero=False
        for j in queue:
            for a in actions:
                k,s=a[j]
                if k not in v:
                    v[k]=s*v[j]
                    queue.append(k)
                elif v[k]!=s*v[j]:
                    zero=True
        done.update(v)
        for j,x in v.items():
            assignment[j]=len(orbits),0 if zero else x
        orbits.append((scores[i],len(v),zero,base in v))

    keys=[i for i,(_,_,z,_) in enumerate(orbits) if not z]
    def simplify(r,b):
        d=Counter()
        for i,v in enumerate(r):
            if v:
                k,s=assignment[i]
                d[k]+=s*v
        F=tuple(d[k] for k in keys)+(b,)
        if not any(F):
            return 0,None
        sign=1 if next(i for i in F if i)>0 else -1
        return sign,tuple(sign*i for i in F)
    raw=[simplify(r,b) for r,b in zip(R,B,strict=True)]
    counts=Counter(r for s,r in raw)
    kept=[r for r in counts if r]
    assert len(kept)==16 and len(keys)==12 and len(orbits)==22 and counts[None]==357
    mapping=[(keys.index(k),s) if s else (0,0) for k,s in map(assignment.get,range(540))]
    table=[(kept.index(r),s) if s else (0,0) for s,r in raw]
    return (R,B),dict(orbits=orbits,names=[f"v{i}" for i in keys],kept=kept,
                    multiplicities=[counts[r] for r in kept], rows=table, variables=mapping)

def expansion(data,raw,x,n):
    R,B=raw
    sol=[x[j]*s for j,s in data["variables"]]
    image=[sum(u*v for u,v in zip(r,sol,strict=True)) for r in R]
    assert image==[n*t for t in B]
    return sol

def absolute(raw):
    R,B=raw
    witness=json.loads((folder/"closed-switch-witness.json").read_bytes())
    assert cs.audit(R,B,witness)==198
    xs=[2*cs.Fraction(s) for j,s in witness["solution"]]
    assert all(x.denominator==1 for x in xs)
    idx=json.loads((folder/"switch-parity.json").read_bytes())
    assert idx==sorted(set(idx)) and all(type(i) is int and 0<=i<len(R) for i in idx)
    assert sum(B[i] for i in idx)%2
    assert all(sum(R[i][j] for i in idx)%2==0 for j in range(540))
    print("full solution times two",len(xs),"rows in parity sum",len(idx))
    t=next(i for i in idx if B[i])
    assert not sum(B[i] for i in idx if i!=t)%2

def request(split,engine,scale):
    q=json.loads((engine/"companions/solver/examples/composition/joint_tensor_lift.json").read_bytes())
    o=q["objects"]["problem"]
    o["ring"]="Z"
    o["left"]=[dict(id="orientation",degree=1,order="0")]
    o["right"]=[dict(id=name,degree=1,order="0") for name in split["names"]]
    panels=[]
    for j,r in enumerate(split["kept"]):
        s=(-1)**j
        panels.append(dict(id=f"eq{j}",order="LR" if s==1 else "RL",
                           coefficients=[str(v*s) for v in r[:-1]],rhs=str(scale*r[-1]),modulus="0"))
    o["panels"]=panels
    return q

def run(engine,out,solver,lean):
    raw,split=decorate()
    absolute(raw)
    expected=[2,-1,-4,8,-2,1,-1,1,-2,1,2,0]
    sol=expansion(split,raw,expected,8)
    print("signed orbits",len(split["orbits"]),"variables",len(expected),"rows",len(split["kept"]),
          "solution times eight",sum(v!=0 for v in sol),flush=True)
    if not out:
        return
    out.mkdir(exist_ok=False,parents=True)
    joint.save(out/"projection.json",split)
    cli=engine/"companions/discovery/composition.py"
    for scale in (4,8):
        tag="times"+str(scale)
        obj=request(split,engine,scale)
        req,folder0=out/(tag+".request.json"),out/tag
        joint.save(req,obj)
        receipt=joint.invoke(cli,"solve",req,lean,["--solver",solver,"--out",folder0])
        assert receipt["formal"] and receipt["objective_met"]==(scale==8)
        proof=folder0/"proof.json"
        assert joint.invoke(cli,"check",req,lean,["--proof",proof])==receipt
        joint.save(out/(tag+".receipt.json"),receipt)
        print(tag,receipt["conclusion"]["decision"],flush=True)
        if scale==8:
            ans=receipt["conclusion"]["decision"]
            assert list(map(int,ans["numerators"]))==expected
            joint.save(out/(tag+".expanded.json"),sol)
        rev=obj["objects"]["problem"]["panels"][2]
        rev["order"]="RL"
        bad=out/(tag+".mutation.json")
        joint.save(bad,obj)
        print("orientation mutation rejected",joint.invoke(cli,"check",bad,lean,
              ["--proof",proof],require_success=False),flush=True)
    render=joint.runpy.run_path(str(engine/"verification/check_composition_lift.py"))["render"]
    code=["module","","public import Init","",
          "/-! Signed orbit restriction for the simultaneous switch correction.",
          "Riemann Encabulator 2.0.0-alpha.11 generated the two decisions.",
          "Reproduce with roadmap/closed_panels.py. These equations use",
          "twelve coordinates, not arbitrary 540-coordinate vectors. -/","",
          "@[expose] public section",""]
    for scale in (4,8):
        proof=json.loads((out/("times"+str(scale))/"proof.json").read_bytes())
        evidence={n["id"]:n["evidence"] for n in proof["candidate"]["nodes"]}
        source,goal=render(dict(kind="joint_tensor_lift",ring="Z"),evidence)
        assert hashlib.sha256(source.encode()).hexdigest()==proof["formal_receipt"]["proof_sha256"]
        assert goal==proof["formal_receipt"]["statement"]
        ns="BeilinsonSoule.Restricted.Times"+str(scale)
        text=source.removeprefix("import Init\n").replace("RE2.Simultaneous",ns)
        code.extend([text.rstrip().replace(" ∧ "," ∧\n    "),"",f"#print axioms {ns}.decision",""])
    src="\n".join(code)
    (out/"Restricted.lean").write_text(src,encoding="utf-8",newline="\n")
    dst=folder.parent/"lean"/"BeilinsonSoule"/"Restricted.lean"
    if dst.exists():
        assert src==dst.read_text(encoding="utf-8")

if __name__=="__main__":
    opts=ArgumentParser(description=__doc__)
    opts.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    for name in ("solver","lean","out"):
        opts.add_argument("--"+name,type=Path)
    p=opts.parse_args()
    if any([p.out,p.solver,p.lean]) and not all([p.out,p.solver,p.lean]):
        opts.error("--out, --solver, --lean must be supplied together")
    run(p.engine,p.out,p.solver,p.lean)
