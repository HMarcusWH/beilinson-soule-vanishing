"""A filtered reduction of the exterior-jet example and an exact perturbation test.

Use the output of web_jets.py, a fresh output directory and checkout a699fe08.
The independent replay engine reads only the inputs, the proof and pinned sources.
"""
from argparse import ArgumentParser
from itertools import combinations
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import subprocess
import sympy as sp


if not __debug__:
    raise RuntimeError("Enable assertions")


def store(name,obj):
    (out/(name+".json")).write_bytes(C.raw(obj))


def verify_chart(raw):
    """Check all coordinates from the two input tables, including the complement."""
    B=D=U=None
    for t in (0,1):
        obj=json.loads((raw/f"order4-{t}.raw.json").read_bytes())
        mon=[[i,n-i] for n in range(5) for i in range(n+1)]
        pairs=[[i,j] for i,j in combinations(range(1,len(mon)),2) if sum(mon[i])+sum(mon[j])<=4]
        assert obj["powers"]==[[1,2],[1,3]]
        assert obj["row_pairs"]==pairs and obj["monomials"]==mon
        M=sp.Matrix(obj["matrix"])
        assert M.shape==(18,10)
        low=[i for i,(l,r) in enumerate(pairs) if sum(mon[l])+sum(mon[r])<=3]
        high=[i for i in range(len(pairs)) if i not in low]
        assert M[low,1::2]==sp.zeros(7,5)
        if t==0:
            B=M[low,::2]
            D=M[high,1::2]
            U=M[high,::2]
            assert M*sp.Matrix(obj["coefficients"])==sp.zeros(18,1)
        else:
            assert M[low,::2]==B and M[high,1::2]==D
            V=M[high,::2]-U
            assert V[:,:-1]==sp.zeros(11,4)
        assert M.rank()==9+t
    c=sp.Matrix([36,-4,-2916,2304,729])
    assert B.rank()==4 and B*c==sp.zeros(7,1)
    assert B[:,:4].rank()==4
    piv=D.T.rref()[1]
    assert piv==(0,1,2,3,7)
    E=sp.Matrix.hstack(*(sp.eye(11).col(j) for j in range(11) if j not in piv))
    A=D.row_join(E)
    a,v=A.inv()*U*c,A.inv()*V*c
    w=sp.Matrix([0,-2,8,0,-1,4])
    assert a==sp.Matrix([36,-sp.Rational(20,9),2916,0,sp.Rational(3645,2)]+[0]*6)
    assert v==sp.Matrix([-72,-sp.Rational(20,3),34992,-27648,sp.Rational(24057,2)]+list(36*w))
    W=sp.Matrix.hstack(w,*(sp.eye(6).col(j) for j in range(6) if j!=4))
    assert abs(W.det())==1
    n=sp.Symbol("n")
    h=n/36
    y=a+h*v
    cols=(U+h*V)*c-D[:,1:]*y[1:5,:]
    reduced=D.row_join(E*W).inv()*D[:,0:1].row_join(cols)
    assert sp.simplify(reduced)==sp.Matrix([[1,36-2*n]]+[[0,0]]*4+[[0,n]]+[[0,0]]*5)
    store("chart",dict(c=list(map(str,c)),pivot=list(piv),point=list(map(str,a)),
                       slope=list(map(str,v)),unimodular=[[int(q) for q in row] for row in W.tolist()]))
    print("order 4 chart checked for symbolic n=36 lambda",flush=True)


def ask(op,data):
    wire=C.raw(["shtuka","solve",dict(operation=op,data=data)])
    ans=json.loads(subprocess.check_output([native],input=wire,timeout=60))
    if "error" in ans:raise ValueError(ans["error"])
    ev=ans["ok"]
    C.check(op,data,ev)
    return ev



def checked(name,op,data,path):
    ev=ask(op,data)
    store(name,dict(operation=op,data=data,evidence=ev))
    # Keep the question and all digests fixed. Change a mathematical answer.
    bad=deepcopy(ev)
    node=bad["result"]
    for k in path[:-1]:
        node=node[k]
    k=path[-1]
    x=node[k]
    if type(x) is bool:node[k]=not x
    elif type(x) is int:node[k]=x+1
    elif type(x) is str:node[k]="fail" if x=="pass" else "pass"
    else:raise TypeError(k)
    try:
        C.check(op,data,bad)
    except ValueError:
        return ev["result"]
    raise AssertionError("altered proof accepted")


def block(n,e):
    return dict(kind="integral_schur",ring="Z",weights=[[e,0],[e,e]],
                differentials=[[["1",str(36-2*n)],["0",str(n)]]],degree=0,
                pivot=dict(rows=[0],columns=[0]),rhs=["0","1"],index=None)


def test(n,e):
    src=block(n,e)
    name=f"tower-{e}-{n}"
    data=dict(source=src,block=0,step=max(4,e+1),stable_by=e,chain_at_most=1)
    r=checked(name,"compressed_tower",data,("reduced","stable_from"))
    sub=r["subject"]
    for side in ("original","reduced"):
        item=r[side]
        orig=side=="original"
        assert item["scope"]=="selected_block"
        assert item["active_pages"]==([0] if orig else [])+([e] if n else [])
        assert item["stable_from"]==(e+1 if n else int(orig))
        assert item["chain_bound"]==int(orig or n!=0)
        assert item["stable_by_met"]==(n==0) and item["chain_at_most_met"]
        tr=item["translation"]["summary"]
        assert tr["W_zero"] and tr["RE_infty_zero"]
        assert tr["boardman_applied"] is False
        assert tr["obligations"]==["theorem_8_2"]
        page=sub["pages" if orig else "reduced_pages"]["evidence"]["result"]["conclusion"]
        assert page["stable_dimension"]==2*int(n==0)
        assert page["stable_from"]==item["stable_from"]
        assert [j for j,m,k in page["pages"] if k]==item["active_pages"]
    assert sub["summary"]["cancelled"]==1 and sub["summary"]["from_page"]==1
    assert sub["summary"]["integral_member"]==(abs(n)==1)
    resp=sub["schur"]["response"]["response"]
    if abs(n)==1:
        assert resp["solution"]==[str((2*n-36)*n),str(n)]
    else:
        assert resp["modulus"]==str(abs(n))
        u,v=map(int,resp["obstruction"])
        assert (u==0 and v!=0) if n==0 else (u%n==0 and v%n!=0)
    print(name,"active",r["original"]["active_pages"],r["reduced"]["active_pages"],
          "member",abs(n)==1,"obligations",tr["obligations"],flush=True)
    return r


def select(e):
    seq=[0,1,-1,2,36,72,0,36]
    data=dict(operation="schur_pages",candidates=[dict(source=block(n,e),block=0)
                                                  for n in seq],threshold=e)
    a=checked(f"select-{e}","select_candidates",data,("decisions",0,"status"))
    assert len(a["witnesses"])==6 and a["metric"]=="stable_by"
    assert a["decisions"]==[dict(status="pass" if n==0 else "fail",witness=seq.index(n))
                             for n in seq]
    print("selection",e,len(seq),"unique",len(a["witnesses"]),flush=True)


def formal(kind,sub,route=None):
    f=root/"companions/solver/examples/composition"/(kind+".json")
    q=R.read(f)
    q["objects"]={q["subject"]:sub}
    q["objective"]["formal"]=True
    if route:
        q["policy"]["allowed_operations"]=["boardman_8_2_v1","whole_w_"+route+"_v1"]
    ans=R.solve(q,R.backend(solver),lean=lean)
    if ans["objective_met"] is not True:raise ValueError(ans)
    replay=R.v.check(q,ans["proof"],lean=lean)
    assert replay["objective_met"]
    return dict(request=q,proof=ans["proof"],verified=replay)


def composition(name,kind,sub,route=None):
    result=formal(kind,sub,route)
    proof=result["proof"]
    v=result["verified"]
    assert v["formal"] and v["assumptions"]==[]
    store("formal-"+name,result)
    receipt=proof["formal_receipt"]
    if isinstance(receipt.get("proof"),str):
        (out/("formal-"+name+".lean")).write_bytes(receipt["proof"].encode("utf-8"))
    bad=deepcopy(proof)
    bad["formal_receipt"]["proof_sha256"]="0"*64
    try:
        R.v.check(result["request"],bad,lean=lean)
    except ValueError:
        print("formal",name,v["scope"],"alteration rejected",flush=True)
        return v["conclusion"]
    raise AssertionError("altered formal receipt accepted")


def module(name,f):
    spec=importlib.util.spec_from_file_location(name,f)
    mod=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


if __name__=="__main__":
    opts=ArgumentParser(description=__doc__)
    for key in ("engine","native","solver","lean","raw","out"):
        opts.add_argument("--"+key,type=Path,required=True)
    arg=opts.parse_args()
    root,native,solver,lean,raw,out=(p.resolve() for p in (arg.engine,arg.native,arg.solver,
                                                            arg.lean,arg.raw,arg.out))
    lean=str(lean)
    out.mkdir(exist_ok=False,parents=True)
    C=module("check_shtuka",root/"verification/check_shtuka.py")
    R=module("composition",root/"companions/discovery/composition.py")
    verify_chart(raw)
    book=C.catalogue()
    assert len(book)==37
    for op,item in sorted(book.items()):
        data=item["data"]
        ev=ask(op,data)
        store("reference-"+op,dict(operation=op,data=data,evidence=ev))
    print("reference examples",len(book),flush=True)
    for e in (1,3,5):
        for n in (0,-1,1,-2,2,36,72):
            t=test(n,e)
            if (n,e)==(36,3):example=t
        select(e)
    print("21 towers and three selections, all mutations rejected",flush=True)
    for side in ("original","reduced"):
        result=composition(side,"parametric",example[side]["subject"])
        assert result["certificate"]["bound"]==1
    result=composition("schur","integral_schur",block(36,3))
    assert result["smith_diagonal"]==["1","36"] and not result["image_member"]
    assert result["reduced"]["differentials"]==[[["36"]]]
    # These are controls for the registered indexed family only.
    for route in ("direct","crossing"):
        family=dict(book["family_pages"]["data"],route=route)
        ans=ask("family_pages",family)
        store("family-"+route,dict(operation="family_pages",data=family,evidence=ans))
        source=dict(kind="filtered_family",source=family["source"],target="colimit")
        composition("registered-"+route,"filtered_family",source,route)
    print("complete",flush=True)
