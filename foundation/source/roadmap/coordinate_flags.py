"""Filtered coordinate intersections and source-bound Encabulator replays.

Run from the root with --engine PATH --solver EXE --out FRESH_DIRECTORY.
All matrices, including changes of frame in the original complexes,
are expressed in ordered columns in the saved certificates.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
import itertools as it
import json
import math
from pathlib import Path
import subprocess
import sys
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions")


def vectors(n,d):
    if n==0:
        if d==0: yield ()
    elif n==1:
        yield (d,)
    else:
        for i in range(d+1):
            for v in vectors(n-1,d-i):
                yield (i,)+v


def columns(A):
    return [
        [str(p) for p in A.col(i)] for i in range(A.cols)]


def chart(L,d,e):
    # Substitute tau for one variable of nonzero coefficient.
    n=len(L)
    idx=list(vectors(n,d))
    T=sp.zeros(len(idx))
    grades=[]
    k=next((i for i,x in enumerate(L) if x),None)
    if k is None:
        return sp.eye(len(idx)),[0]*len(idx)
    for t,v in enumerate(idx):
        grades.append(e*v[k])
        for a in vectors(n,v[k]):
            out=tuple(b+c-(v[k] if j==k else 0) for j,(b,c) in enumerate(zip(v,a)))
            coeff=math.factorial(v[k])//math.prod(map(math.factorial,a))
            T[idx.index(out),t]+=coeff*math.prod(l**b for l,b in zip(L,a))
    assert T.det()!=0
    return T,grades


def source(L,d,e):
    n=len(L)
    positions=[]
    frames=[]
    grade=[]
    for p in range(n+1):
        for I in it.combinations(range(n),p):
            chart_i,g=chart([v for j,v in enumerate(L) if j not in I],d,e)
            if not g: continue
            frames.append(chart_i)
            grade+=g
            for v in vectors(n-p,d):
                itv=iter(v)
                positions.append([I,tuple(0 if i in I else next(itv) for i in range(n))])
    degrees=[len(I) for I,v in positions]
    D=sp.zeros(len(positions))
    for k,(I,v) in enumerate(positions):
        for i in range(n):
            if i in I or v[i]: continue
            J=tuple(sorted(I+(i,)))
            D[positions.index([J,v]),k]=(-1)**J.index(i)
    V=sp.diag(*frames)
    assert (D*D).is_zero_matrix
    A=V.inv()*D*V
    assert (V*A-D*V).is_zero_matrix
    assert all(not a or degrees[i]==degrees[j]+1 and grade[i]>=grade[j]
               for (i,j),a in A.todok().items())
    return positions,D,V,A,degrees,grade


def split(A,k,g):
    # Filtration-preserving basis. Every image pivot has smallest
    # target grade in its column. Process higher source grades first.
    N=len(g)
    eye=sp.eye(N)
    pivot={}
    cycles=[]
    for i in sorted(range(N),key=lambda j:(-g[j],j)):
        u,v=eye.col(i),A.col(i)
        while not v.is_zero_matrix:
            j=min((a for a in range(N) if v[a]),key=lambda a:(g[a],a))
            if j not in pivot:
                pivot[j]=(u,v,i)
                break
            a,b,_=pivot[j]
            t=v[j]/b[j]
            u-=t*a
            v-=t*b
        else:
            cycles.append((i,u))
    B=[]
    grades=[]
    degrees=[]
    atoms=[]
    for j,(u,v,i) in pivot.items():
        assert A*u==v and (A*v).is_zero_matrix
        B.extend([u,v])
        grades.extend([g[i],g[j]])
        degrees.extend([k[i],k[j]])
        atoms.append([k[i],g[i],g[j]])
    # Add the remaining cycles by decreasing filtration grade.
    for i,u in cycles:
        if sp.Matrix.hstack(*B,u).rank()>len(B):
            B.append(u)
            degrees.append(k[i])
            grades.append(g[i])
    assert len(B)==N
    P=sp.Matrix.hstack(*B)
    assert P.det()!=0
    assert sorted(zip(g,k))==sorted(zip(grades,degrees))
    assert all(not a or grades[j]<=g[i] and degrees[j]==k[i]
               for (i,j),a in P.todok().items())
    J=sp.zeros(N)
    for j in range(len(pivot)): J[2*j+1,2*j]=1
    assert A*P==P*J
    return P,J,degrees,grades,atoms

def verify(g,ev,stem):
    result,work=S.check(g,ev,max_work=10000000)
    assert result==ev["result"]["conclusion"]
    obj=dict(scope=S.provider(g)["scope"],conclusion=result,allowed_assumptions=[])
    lim=dict(construct_work=10000000,replay_work=10000000,max_bits=65536,max_attempts=1)
    req=dict(goal=g,objective=obj,limits=lim,mode="auto")
    file=out/(stem+".request.json")
    file.write_bytes(T.rc.canonical(req))
    answer=json.loads(subprocess.check_output([solver,"solve","--request",file],timeout=150))
    assert answer["objective_met"] is True
    assert S.raw(answer["evidence"])==S.raw(ev)
    assert S.check(g,answer["evidence"],max_work=10000000)[0]==result
    (out/(stem+".evidence.json")).write_bytes(T.rc.canonical(answer["evidence"]))
    bad=deepcopy(ev)
    if g["kind"]=="flag.joint":
        bad["result"]["proof"]["quadrants"][-1][2]+=1
    else:
        bad["result"]["proof"]["cells"][0][-1]+=1
    try:
        S.check(g,bad,max_work=10000000)
    except ValueError:
        pass
    else:
        raise AssertionError("altered proof accepted")
    counts["mutations_rejected"]+=1
    counts["native"]+=1


def block(A,k,g,name):
    src=dict(kind="spectral.page",method="filtered_lifts",
        format="encabulator/solver-goal-v1",ring="Q",
        complex=dict(grading="cochain",degrees=k,d=columns(A)),
        filtration=g,page=0)
    v=T.kit.solve(src)["result"]
    req,ev=T.page_example(src,v,counts)
    verify(req,ev,name)
    return v["degree_pairs"]


def run(L,d,e,name):
    pos,D,V,A,k,g=source(L,d,e)
    P,J,m,w,pairs=split(A,k,g)
    cells=len(k)
    n=len(L)
    h=L.count(0)
    a=n-h
    supported=math.comb(d-1,n-1)
    late=math.comb(d-1,h) if a>=2 else 0
    assert cells==2*len(pairs)+supported
    assert all(i==j or j-i==e and q==a-2 and j%e==0
               for q,i,j in pairs)
    delayed=sorted((q,i,j) for q,i,j in pairs if i!=j)
    prediction=[]
    if a>=2:
        for t in range(d):
            count=math.comb(t-1,h-1) if h and t else int(h==t==0)
            prediction.extend([(a-2,e*(d-t-1),e*(d-t))]*count)
    assert delayed==sorted(prediction) and len(delayed)==late
    assert all(v==0 for v in m[2*len(pairs):])
    # The grades, degree labels and conjugation directly certify the
    # decomposition into two-term complexes and closed singletons.
    src=dict(label=name,form=L,d=d,spacing=e,positions=pos,differential=columns(D),
        chart=columns(V),degrees=k,filtration=g,basis=columns(P),split=columns(J),
        new_degrees=m,new_grades=w,pairs=pairs)
    (out/(name+".frame.json")).write_bytes(T.rc.canonical(src))
    recovered=[]
    if cells<=12:
        recovered=block(A,k,g,name+".full")
    else:
        for start in range(0,cells,12):
            sl=slice(start,min(start+12,cells))
            recovered+=block(J[sl,sl],m[sl],w[sl],name+f".{start}")
    assert sorted(pairs)==sorted(recovered)
    print("intersection",name,"dim",cells,"d0",len(pairs)-late,
        "delayed",delayed,"limit",supported,flush=True)
    counts["unsplit" if cells<=12 else "split"]+=1


def monomials(n,d):
    if d<0 or n<0: return 0
    return math.comb(n+d-1,d) if n else int(d==0)


def two_flags(A,B,d,name):
    left,m=chart(A,d,1)
    right,n=chart(B,d,1)
    g=dict(kind="flag.joint",method="flag_joint",format="encabulator/solver-goal-v1",
        ring="Q",n=len(n),left=dict(basis=columns(left),levels=m),
        right=dict(basis=columns(right),levels=n))
    ev=T.flag_example(g)
    verify(g,ev,name)
    count=Counter(tuple(t) for t in ev["result"]["conclusion"]["joint"])
    if sp.Matrix([A,B]).rank()==2:
        expected=Counter({(i,j):monomials(len(A)-2,d-i-j)
            for i in range(d+1) for j in range(d+1)})
    else:
        expected=Counter(zip(m,n)) if not any(A) or not any(B) else Counter(zip(m,m))
    assert count==expected
    counts["flags"]+=1
    print("flag",name,"dim",len(n),"position",
        ev["result"]["conclusion"]["pos"],flush=True)


if __name__=="__main__":
    opts=ArgumentParser(description=__doc__)
    for key in ("engine","solver","out"):
        opts.add_argument("--"+key,type=Path,required=True)
    arg=opts.parse_args()
    root,solver,out=(p.resolve() for p in (arg.engine,arg.solver,arg.out))
    sys.path.insert(0,str(root/"companions/solver/tests"))
    import test_flag_ranks as T
    S=T.S
    counts=Counter()
    out.mkdir(exist_ok=False,parents=True)
    for n in range(2,6):
        A=[1]*n
        for d in range(1,5):
            if monomials(n,d)>16: continue
            B=list(range(1,n+1))
            two_flags(A,B,d,f"independent-{n}-{d}")
    two_flags([1,1,1],[-2,-2,-2],4,"same")
    two_flags([1,1,1],[0,0,0],4,"zero")
    for L,d,e in [
        ([1,1],4,1),([1,1,1],1,1),([1,1,1],1,3),([1,-3,2],1,2),
        ([1,1,0],1,3),([1,1,1],2,2),([1,1,1],3,1),([1,1,0],4,3),
        ([0,1,0],3,2),([1,1,1,1],1,1),([1,-2,3,-4],2,3),
        ([1,0,1,0],4,1),([1,1,1,1,1],1,2)]:
        run(L,d,e,"form-"+"_".join(map(str,L))+f"-deg{d}-gap{e}")
    print("counts",dict(sorted(counts.items())),flush=True)
