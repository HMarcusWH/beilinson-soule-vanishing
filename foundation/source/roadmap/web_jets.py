"""Exterior jets and the five-direction threshold.
Use the absolute shtuka build ac628d3f and a fresh output directory.
"""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction as Q
import json
from itertools import combinations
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


def coeffs(v):
    return [[f"c{i:03d}",str(t)] for i,t in enumerate(v) if t]


def batch(M,T,ok,name):
    assert len(T)==len(ok) and M.rank()==M.cols
    g=dict(format="encabulator/solver-goal-v1",kind="relation.batch",ring="Q",
           method="shared_reduction",variables=[f"h{i:03d}" for i in range(M.cols)],
           blocks=[dict(id="jet",columns=[coeffs(M.col(i)) for i in range(M.cols)],
                        targets=[coeffs(t) for t in T])])
    ev=ask(g,dict(type="relation_batch",decided=True,members=ok),name)
    for i,t in enumerate(T):
        if not ok[i]:
            assert M.row_join(t).rank()==M.cols+1
            continue
        v=sp.zeros(M.cols,1)
        for k,r in ev["leaf"][i]["certificate"]["solution"]:
            v[k]=sp.Rational(r)
        assert M*v==t


def moment(r,b):
    # The first possible bidegree of an exterior relation of depth b is (b,b+1).
    # All rows including repeated mixed powers are kept in M.
    a=b
    n=a+b+1
    slopes=[0,1,-2,-1,sp.Rational(-1,2)]+list(range(2,r+2))
    slopes=slopes[:r]
    assert len(set(slopes))==r and 2<=r<=12
    M=sp.Matrix([[t**(u+v) for t in slopes] for u in range(a+1) for v in range(b+2)])
    V=sp.Matrix([[t**j for t in slopes] for j in range(n+1)])
    k=min(r,n+1)
    assert M.rank()==V.rank()==k
    assert V[:k,:k].det()==math.prod(y-x for x,y in combinations(slopes[:k],2))
    name=f"moment-{r}-{b}"
    if k==r:
        batch(M,[M.col(0)+M.col(-1)],[True],name)
    else:
        batch(M[:,:k],[M.col(i) for i in range(k,r)],[True]*(r-k),name)
    # Jet bases at the first and last chosen directions. Changing the data
    # to coincident directions must change the joint relative position.
    raw=dict(order=r,dimension=1,nodes=[
        dict(at=str(t),basis=[["1"]],levels=[0]) for t in [slopes[0],slopes[-1]]])
    lifted=jets.compile_jets(raw)
    jets.verify_lift(raw,lifted)
    left,right=lifted["states"]
    store(name+".lift",dict(source=raw,lifted=lifted))
    for j,f in enumerate((right,left)):
        g=dict(format="encabulator/solver-goal-v1",kind="flag.joint",ring="Q",
               method="flag_joint",n=r,left=left,right=f)
        check=T.flag_example(g)
        result=check["result"]["conclusion"]
        assert result["joint"]==[[i,i if j else r-1-i] for i in range(r)]
        assert ask(g,result,name+f".flag{j}")==check
    print(name,"mixed",M.shape,"rank",k,"free",r-k,"negative",3,flush=True)


def wedge(u,v):
    return sp.Matrix([u[i]*v[j]-u[j]*v[i] for i,j in pairs])


def check_planes():
    # Coordinates are X,A,Y,B,Z in this order.
    x,a,y,b,z=[sp.eye(5).col(i) for i in range(5)]
    vt=[x,y,x-y,a-b,x-y-a+b]
    wt=[a,b,z-y,z-b,z-y-a]
    weights=[1,-1,-1,1,1]
    cols=[]
    for i in range(5):
        cols.append(sp.Matrix([vt[i][j]*wt[i][k]-vt[i][k]*wt[i][j]
                             for j,k in combinations(range(5),2)]))
    M=sp.Matrix.hstack(*cols)
    assert M.rank()==4 and M*sp.Matrix(weights)==sp.zeros(10,1)
    assert all(sp.Matrix.hstack(*[w[i] for i in idx for w in (vt,wt)]).rank()==min(5,2*n)
               for n in (1,2,3) for idx in combinations(range(5),n))
    for i in range(5):
        changed=weights[:]
        changed[i]*=-1
        assert M*sp.Matrix(changed)!=sp.zeros(10,1)
    batch(M[:,:4],[-M.col(4),sp.eye(10).col(0)+sp.eye(10).col(1)],[True,False],"planes")
    print("planes",M.shape,"rank",M.rank(),"sign reversals",5,"negative",1,flush=True)


def coordinates(shift):
    # Use x=2+U, y=3+U+V, a transverse point with both tangent variables visible.
    x=2+U
    y=3+U+V
    return (x,y,x/y,(1-x)/(1-y),x*(1-y)/(y*(1-x))+shift*U**2)


def expansion(f):
    n,d=sp.cancel(f).as_numer_denom()
    N=sp.Poly(n,U,V)
    D=sp.Poly(d,U,V)
    t=D.coeff_monomial((0,0))
    assert t
    row={}
    for i,j in mon:
        row[i,j]=(N.coeff_monomial((i,j))-sum(c*row[i-u,j-v]
                    for (u,v),c in D.terms() if (u or v) and i>=u and j>=v))/t
    return sp.Matrix([row[m] for m in mon])


def actual(d,shift):
    global mon,pairs
    mon=[(a,b-a) for b in range(d+1) for a in range(b+1)]
    pairs=[(i,j) for i,j in combinations(range(1,len(mon)),2) if sum(mon[i])+sum(mon[j])<=d]
    powers=[(a,b) for a in range(1,d) for b in range(a+1,d) if a+b<=d]
    columns=[]
    z=[]
    slopes=[]
    for f,sign in zip(coordinates(shift),(1,-1,-1,1,1),strict=True):
        c=f.subs({U:0,V:0})
        assert c!=0 and c!=1
        h=expansion(f-c)
        slopes.append(h[1]/h[2])
        vals=[0,h]+[expansion((f-c)**a) for a in range(2,d)]
        for a,b in powers:
            columns.append(wedge(vals[a],vals[b]))
            def A(m):return (-1)**(m-1)/(m*c**m)
            def B(m):return -1/(m*(1-c)**m)
            z.append(sign*(A(a)*B(b)-A(b)*B(a)))
    assert slopes==[0,1,-2,-1,-sp.Rational(1,2)]
    M=sp.Matrix.hstack(*columns)
    rank=M.rank()
    if shift==0 or d==3:
        assert M*sp.Matrix(z)==sp.zeros(M.rows,1)
        assert rank==M.cols-1 and z[0]
    else:
        assert M*sp.Matrix(z)!=sp.zeros(M.rows,1) and rank==M.cols
    store(f"order{d}-{shift}.raw",dict(powers=powers,monomials=mon,row_pairs=pairs,
          coefficients=list(map(str,z)),matrix=[list(map(str,row)) for row in M.tolist()]))
    batch(M[:,1:],[M.col(0),M.col(1)+2*M.col(-1)],[rank<M.cols,True],f"order{d}-{shift}")
    print("order",d,"shift",shift,"shape",M.shape,"rank",rank,"negative",1,flush=True)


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
    U,V=sp.symbols("U V")
    for d in (1,2,3,4):
        for r in (2*d+2,2*d+3,2*d+4):
            moment(r,d)
    check_planes()
    for d in (3,4,5,6):
        actual(d,0)
        actual(d,1)
