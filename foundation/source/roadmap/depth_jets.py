"""Taylor lifts and four deep symbols on Y^2=X^3-X+1 over Qbar.
Hermite conditions use RE2's ordered jet frames. Both frame and
coefficient proofs are independently replayed and mutation-tested.
"""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
import json
import math
from pathlib import Path
import subprocess
import sys
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions")


def store(name,data):
    f=out/(name+".json")
    f.write_bytes(T.rc.canonical(data))
    return f


def ask(goal,conclusion,name):
    objective=dict(scope=S.provider(goal)["scope"],conclusion=conclusion,allowed_assumptions=[])
    limits=dict(construct_work=10000000,replay_work=10000000,max_bits=65536,max_attempts=1)
    f=store(name+".request",dict(goal=goal,objective=objective,limits=limits,mode="auto"))
    answer=json.loads(subprocess.check_output([solver,"solve","--request",f],timeout=150))
    assert answer["objective_met"] is True
    ev=answer["evidence"]
    assert S.check(goal,ev,max_work=10000000)[0]==conclusion
    store(name+".evidence",ev)
    bad=deepcopy(ev)
    if goal["kind"]=="flag.joint":
        bad["result"]["proof"]["quadrants"][-1][2]+=1
    else:
        bad["leaf"].pop()
    try:
        S.check(goal,bad,max_work=10000000)
    except ValueError:
        return ev
    raise AssertionError("altered proof accepted")


def jets_of_y(a,y,d):
    assert y*y==a**3-a+1 and y!=0
    q=[Q(y)]
    rhs=[y*y,3*a*a-1,3*a,1]
    for j in range(1,d):
        old=sum(q[i]*q[j-i] for i in range(1,j))
        q.append((Q(rhs[j] if j<len(rhs) else 0)-old)/(2*y))
    assert all(sum(q[i]*q[j-i] for i in range(j+1))==(rhs[j] if j<4 else 0) for j in range(d))
    return q


def ord_jet(q):
    return next(i for i,v in enumerate(q) if v)


def coeffs(v):
    return [[f"c{i:02d}",str(t)] for i,t in enumerate(v) if t]


def solve(sites,name):
    orders=[]
    rhs=[]
    vals=[]
    for a,y,b in sites:
        t=jets_of_y(a,y,30)
        vx=ord_jet([t[0]-1]+t[1:])
        vy0=ord_jet([t[0]-a-1,t[1]-1]+t[2:])
        vy=vy0-int(a==-1)
        p=2*b+abs(vx)+abs(vy)
        d=p+max(vx,vy0)
        orders.append(d)
        rhs+=t[:d]
        vals.append((vx,vy))
    N=sum(orders)
    assert 1<=N<=12
    raw=dict(order=N,dimension=1,nodes=[
        dict(at=str(a),basis=[["1"]],levels=[0]) for a,y,b in sites])
    lifted=jets.compile_jets(raw)
    jets.verify_lift(raw,lifted)
    frames=lifted["states"]
    store(name+".jets",dict(sites=sites,orders=orders,source=raw,lifted=lifted))
    for j in range(1,len(frames)):
        g=dict(format="encabulator/solver-goal-v1",kind="flag.joint",ring="Q",
               method="flag_joint",n=N,left=frames[j-1],right=frames[j])
        check=T.flag_example(g)
        result=check["result"]["conclusion"]
        assert result["joint"]==[[i,N-1-i] for i in range(N)]
        assert ask(g,result,name+f".flag{j}")==check
    rows=[]
    for (a,y,b),d,frame in zip(sites,orders,frames,strict=True):
        M=sp.Matrix(frame["basis"]).applyfunc(sp.Rational).T
        jets_rows=M.inv()[:d,:]
        for j in range(d):
            assert list(jets_rows.row(j))==[math.comb(k,j)*a**(k-j) if k>=j else 0 for k in range(N)]
        rows+=jets_rows.tolist()
    M=sp.Matrix(rows)
    det=math.prod((b[0]-a[0])**(i*j) for m,(a,i) in enumerate(zip(sites,orders))
                  for b,j in list(zip(sites,orders))[m+1:])
    assert M.det()==det and det
    # Second RHS measures the last degree of freedom in the same solve.
    rhs2=[0]*(N-1)+[1]
    batch=dict(format="encabulator/solver-goal-v1",kind="relation.batch",ring="Q",
               method="shared_reduction",variables=[f"h{i:02d}" for i in range(N)],
               blocks=[dict(id="jet",columns=[coeffs(M.col(i)) for i in range(N)],
                            targets=[coeffs(rhs),coeffs(rhs2)])])
    ev=ask(batch,dict(type="relation_batch",decided=True,members=[True,True]),name+".hermite")
    for j,R in enumerate([rhs,rhs2]):
        u=ev["leaf"][j]["certificate"]["solution"]
        v=sp.zeros(N,1)
        for k,r in u: v[k]=sp.Rational(r)
        assert M*v==sp.Matrix(R)
        if not j: H=sum(c*X**i for i,c in enumerate(v))
    assert sp.rem(H**2-(X**3-X+1),math.prod((X-a)**d for (a,y,b),d in zip(sites,orders)),X)==0
    return H,vals,orders,det

def witness(sites,name):
    H,vals,orders,det=solve(sites,name)
    x,y=Y-1,(Y-X-1)/(X+1)
    u,v=H-1,(H-X-1)/(X+1)
    plus=sp.Poly(H**2-(X**3-X+1),X)
    assert not plus.is_zero
    diff=[]
    for (a,y0,b),d in zip(sites,orders):
        assert H.subs(X,a)==y0
        # The conjugate branch has nonzero constant error.
        assert H.subs(X,a)+y0!=0
        r=next(i for i,c in enumerate(reversed(sp.Poly(plus.as_expr().subs(X,X+a),X).all_coeffs())) if c)
        assert r>=d
        diff.append(r)
    pairs=[]
    for j,(f,w) in enumerate([(y,x/u-1),(u,y/v-1)]):
        order=[q[1-j] for q in vals]
        G=[b+max(0,-l) for (a,y0,b),l in zip(sites,order)]
        g=math.prod((X-a)**c for (a,y0,b),c in zip(sites,G))
        for t,z in enumerate([f*g,g]):
            left=(1-z)/(1+w)
            right=(1+w/z)/(1+w)
            assert sp.cancel(1-left-z*right)==0
            bounds=[]
            for (a,y0,b),l,k,(i1,i2),r in zip(sites,order,G,vals,diff,strict=True):
                z_order=k+(1-t)*l
                w_order=r-(i1 if j==0 else i2+int(a==-1))
                assert z_order>=b and w_order-z_order>=b
                bounds.append([z_order,w_order-z_order])
            pairs.append(dict(sign=(-1)**(t+j),left=str(left),right=str(right),
                              orders_of_z_and_w_over_z=bounds))
    store(name+".symbols",dict(curve="Y^2=X^3-X+1",x=str(x),y=str(y),sites=sites,
        values=vals,requested_precision=orders,actual_precision=diff,
        approximating_polynomial=str(H),determinant=str(det),terms=pairs))
    print(name,"orders",orders,"attained",diff,"valuations",vals,"det",det,
          "terms",len(pairs),"rejected",len(sites),"branches",len(sites),flush=True)


if __name__=="__main__":
    opts=ArgumentParser(description=__doc__)
    for key in ("engine","solver","out"):
        opts.add_argument("--"+key,type=Path,required=True)
    arg=opts.parse_args()
    root,solver,out=(p.resolve() for p in (arg.engine,arg.solver,arg.out))
    sys.path.insert(0,str(root/"companions/solver/tests"))
    import test_flag_ranks as T
    S=T.S
    import jets
    out.mkdir(exist_ok=False,parents=True)
    X,Y=sp.symbols("X Y")
    witness([(-1,1,1),(0,1,1),(3,5,1)],"three")
    witness([(0,1,2),(3,-5,1)],"opposite")
    witness([(1,1,2),(3,5,3)],"high")
