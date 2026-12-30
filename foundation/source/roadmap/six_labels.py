"""Six labels for five points. Static identities and finite-field exhaustions.

python -X utf8 -IB roadmap/six_labels.py --engine ../RE2-alpha11
Add --full to test three larger fields. Use --solver EXE --lean LEAN --out
DIR for native certificate replay on the selected relation system.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import math
import runpy
import json
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

here=Path(__file__).parent
helper=runpy.run_path(str(here/"split_fillings.py"))
duads=[[0,1],[2,3],[4,5],[2,4],[0,5],[1,3],[3,5],[1,2],[0,4],[0,2],[3,4],[1,5],[1,4],[2,5],[0,3]]


def symmetries():
    steps=[[1,0,4,5,2,3],[2,3,0,1,5,4],[1,0,5,4,3,2],[2,4,0,5,1,3],[1,0,2,3,4,5]]
    pairs=Counter()
    for n,size in [(4,120),(5,720)]:
        q=[tuple(range(6))]
        seen=set(q)
        for t in q:
            for step in steps[:n]:
                s=tuple(t[i] for i in step)
                if s not in seen:
                    seen.add(s)
                    q.append(s)
            if n==4:
                pairs[tuple(sorted(t[:2]))]+=1
        assert len(q)==size
    assert len(pairs)==15 and set(pairs.values())=={8}
    assert sorted(map(tuple,duads))==list(combinations(range(6),2))
    print("permutations 120+chord -> 720, stabilizers",set(pairs.values()),flush=True)


def field(p,re2,full):
    # Quadratic field written with i^2=-1, and direct enumeration of norm-one elements.
    assert p%4==3 and all(p%d for d in range(2,math.isqrt(p)+1))
    v=list(product(range(p),repeat=2))
    one=(1,0)
    zero=(0,0)
    def mul(x,y):
        a,b=x
        c,d=y
        return (a*c-b*d)%p,(a*d+b*c)%p
    def sub(x,y):
        return (x[0]-y[0])%p,(x[1]-y[1])%p
    def conj(x):
        return x[0],-x[1]%p
    def norm(x):
        return (x[0]**2+x[1]**2)%p
    def div(x,y):
        return mul(mul(x,conj(y)),(pow(norm(y),-1,p),0))
    U=[x for x in v if norm(x)==1]
    assert len(U)==p+1 and U[0]!=one
    idx={x:i for i,x in enumerate(U)}
    I=idx[one]
    J=idx[p-1,0]
    M=[[idx[mul(x,y)] for y in U] for x in U]
    V=[idx[conj(x)] for x in U]
    def quotient(i,j):
        return M[i][V[j]]
    def direction(x):
        return idx[div(x,conj(x))]

    def normalize(r,L):
        # x_i = kappa * L_i and kappa^2 = r. Rechoose any first entry.
        return min((M[M[r][a]][a],tuple(sorted(M[V[a]][b] for b in L))) for a in set(L))

    def products(r,L):
        return [M[M[r][a]][b] for a,b in combinations(L,2)]

    def good(r,L):
        return I not in products(r,L)

    def valid(r,L):
        e=M[M[r][r]][r]
        for x in L:
            e=M[e][x]
        if e!=I: return False
        return all(sum(U[M[r][i]][j]-U[V[i]][j] for i in L)%p==0 for j in [0,1])

    def chart(A,B,C,D,E):
        r=quotient(M[M[A][D]][E],M[B][C])
        L=(I,quotient(A,r),V[E],quotient(E,M[C][r]),quotient(E,M[B][r]),quotient(D,r))
        expected=[A,V[C],quotient(C,A),V[B],D,quotient(B,D),
                  quotient(B,A),quotient(A,E),quotient(E,B),quotient(M[A][D],M[B][C]),
                  quotient(E,M[A][D]),quotient(M[B][C],E),
                  quotient(C,D),quotient(D,E),quotient(E,C)]
        assert expected==[M[M[r][L[a]]][L[b]] for a,b in duads]
        assert valid(r,L)
        return normalize(r,L)

    def triangle(X,Y,Z):
        b,c,d=(M[i][j] for i,j in [X,Y,Z])
        r=V[M[M[b][c]][d]]
        L=[M[i][m] for W,m in ((X,c),(Y,d),(Z,b)) for i in W]
        assert valid(r,L) and good(r,L)
        return normalize(r,L)

    def rev(t):
        r,A=t
        return normalize(V[r],tuple(V[x] for x in A))

    def block(z):
        def flip(i):
            return idx[div(sub(z,U[i]),sub(one,mul(conj(z),U[i])))]
        f=list(map(flip,range(len(U))))
        assert all(f[j]==i for i,j in enumerate(f))
        P=[(i,j) for i,j in enumerate(f) if i<=j]
        assert len({M[i][j] for i,j in P})==len(P)
        diam=[(i,j) for i,j in P if M[i][J]==j]
        assert len(diam)==(int(pow(norm(z),(p-1)//2,p)==1) if z!=zero else len(P))
        return P,diam[0] if diam else P[0]

    def moment(t):
        a=Counter()
        for x in products(*t):
            if x<V[x]:a[x]+=1
            if V[x]<x:a[V[x]]-=1
        return {k:x for k,x in a.items() if x}

    def face(Y):
        u,v,w=Y
        return piv[tuple(sorted(Y))]

    reps={norm(x):x for x in v if norm(x)!=1}
    assert len(reps)==p-1
    allcells=set()
    counts=Counter()
    rels=[]
    base=[]
    types=Counter()
    for s,z in sorted(reps.items()):
        P,basept=block(z)
        piv={}
        counts[len(P)]+=1
        for t in combinations(P,3):
            c=triangle(*t)
            assert triangle(t[1],t[2],t[0])==c
            assert triangle(t[2],t[1],t[0])==rev(c)
            allcells.add(c)
            allcells.add(rev(c))
            piv[t]=c
        for T in combinations(P,4):
            col=Counter()
            for i,a in enumerate(T):
                col[face(T[:i]+T[i+1:])]+=(-1)**i
            rels.append(col)
            if basept in T: base.append(col)

    def check_chart():
        count=0
        allv=set()
        off=[z for z in v if z[1]]
        arg={z:direction(z) for z in v if z!=zero}
        for u,w in product(off,repeat=2):
            if u==w:continue
            A,B,C,D,E=arg[u],arg[w],arg[sub(one,u)],arg[sub(one,w)],arg[sub(u,w)]
            if A==B or C==D or M[A][D]==M[B][C]:continue
            lab=chart(A,B,C,D,E)
            assert good(*lab)
            assert chart(A,B,C,quotient(M[B][C],E),quotient(M[B][C],D))==lab
            # The three pairs at 0,1,infinity respectively.
            X=(quotient(A,E),V[B])
            Y=(quotient(C,E),V[D])
            Z=(V[E],I)
            assert triangle(X,Y,Z)==lab
            allv.add(lab)
            count+=1
        assert allv==allcells, (len(allv),len(allcells))
        return count

    # Check oddness independently under the simultaneous sign quotient.
    cells=sorted(t for t in allcells if t<rev(t))
    labels={v:j for j,v in enumerate(cells)}
    A=[moment(t) for t in cells]
    for t in allcells:
        assert rev(rev(t))==t and moment(t)=={j:-c for j,c in moment(rev(t)).items()}
        if t==rev(t):assert not moment(t)

    def column(w):
        a,b=Counter(),Counter()
        for t,k in w.items():
            r=rev(t)
            if r==t:continue
            i=labels[min(r,t)]
            a[i]+=k*(1 if t<r else -1)
        for i,k in a.items():
            for j,c in A[i].items():
                b[j]+=c*k
        assert not any(b.values())
        return {i:k for i,k in a.items() if k}

    cols=[column(w) for w in rels]
    subcols=[column(w) for w in base]
    rank=re2["rank"]
    d,e=rank(A),rank(subcols)
    assert e==rank(cols)
    assert d+e==len(cells),(p,len(cells),d,e)
    tests=check_chart() if p<=11 or full and p<=19 else "-"
    if p<=11:
        T=set()
        for r in range(p+1):
            for rest in combinations_with_replacement(range(p+1),5):
                L=(I,)+rest
                if valid(r,L) and good(r,L):
                    T.add(normalize(r,L))
        assert T==allcells
    for t in cells:
        r,vs=t
        pairs=[(i,j) for i,j in combinations(range(6),2) if vs[j]==M[J][vs[i]]]
        types[int(bool(pairs))]+=1
    print(p,"charts",tests,"all",len(allcells),"signed",len(cells),"diameter",types[1],
      "relations",len(subcols),"/",len(cols),"ranks",e,d,flush=True)
    return cells,A,subcols


def integral(p,A,B):
    from flint import fmpz_mat
    S=sorted(set().union(*A))
    M=fmpz_mat([[a.get(s,0) for a in A] for s in S])
    D=M.snf()
    diag=[int(D[j,j]) for j in range(len(S))]
    assert diag==[1]*(len(S)-1)+[(p+1)*(p*p+1)//4]
    print("moment index",diag[-1],end=" ",flush=True)
    # Unimodular reductions only. After one unit column pivot, omit
    # its coordinate. A remaining column without a unit is deferred.
    n=len(A)-len(S)
    basis={}
    keep=B
    while keep:
        size=len(basis)
        new=[]
        for b in sorted(keep,key=len):
            col=dict(b)
            while ixs:={i for i in col if i in basis}:
                i=min(ixs,key=lambda j:basis[j][0])
                t=col.pop(i)
                for j,u in basis[i][1].items():
                    s=col.get(j,0)-t*u
                    if s:col[j]=s
                    else:col.pop(j,None)
            if not col:continue
            if units:=[i for i,c in col.items() if abs(c)==1]:
                i=max(units)
                t=col.pop(i)
                basis[i]=len(basis),{j:s*t for j,s in col.items()}
            else:
                new.append(col)
            if len(basis)==n:
                # The moment matrix has rank len(S). Its kernel has
                # rank n and contains this saturated rank n sublattice.
                print("unit pivots",n,flush=True)
                return
        if len(basis)==size:
            break
        keep=new
    rem=[i for i in range(len(A)) if i not in basis]
    assert n>=len(basis)
    if n>len(basis):
        E=fmpz_mat([[c.get(j,0) for j in rem] for c in new]).snf()
        assert all(E[i,i]==1 for i in range(n-len(basis)))
    print("unit pivots",len(basis),"remaining units",n-len(basis),flush=True)


def native(engine,solver,lean,out,data):
    sys.path.insert(0,str(here))
    import alpha11_panels as tools
    out.mkdir(exist_ok=False,parents=True)
    cli=engine/"companions/discovery/composition.py"
    cells,A,B=data
    assert len(cells)==7
    S=sorted(set().union(*A))
    K=[[0,1,1,2,0,0,0],[-1,1,1,0,1,0,0],[-1,0,-1,1,0,1,0],[-1,1,2,1,0,0,1]]
    for v in K:
        assert all(not sum(a.get(s,0)*b for a,b in zip(A,v,strict=True)) for s in S)
    tools.save(out/"seven.json",dict(cells=cells,moments=A,pencils=B,cycles=K))
    for tag,C,rows,rhs,ok in ([(f"cycle{j}",B,list(range(7)),v,True) for j,v in enumerate(K)]+
            [(f"angle{t}",A,S,[0,t,0],t==100) for t in (50,20,100)]):
        req=out/(tag+".request.json")
        obj=json.loads((engine/"companions/solver/examples/composition/joint_tensor_lift.json").read_bytes())
        prob=obj["objects"]["problem"]
        prob.update(ring="Z",left=[dict(id="orientation",degree=1,order="0")],
            right=[dict(id=f"x{i}",degree=1,order="0") for i in range(len(C))])
        panels=[]
        for i,k in enumerate(rows):
            s=(-1)**i
            panels.append(dict(id=f"row{k}",order="LR" if s==1 else "RL",
                coefficients=[str(s*c.get(k,0)) for c in C],
                rhs=str(rhs[i]),modulus="0"))
        prob["panels"]=panels
        tools.save(req,obj)
        receipt=tools.invoke(cli,"solve",req,lean,["--solver",solver,"--out",out/tag])
        proof=out/tag/"proof.json"
        assert receipt["formal"] and receipt["objective_met"]==ok
        assert tools.invoke(cli,"check",req,lean,["--proof",proof])==receipt
        tools.save(out/(tag+".receipt.json"),receipt)
        ans=receipt["conclusion"]["decision"]
        if ok:
            weights=list(map(int,ans["numerators"]))
            assert [sum(c.get(s,0)*w for c,w in zip(C,weights,strict=True)) for s in rows]==rhs
        print(tag,ans,flush=True)
        i=next(i for i,b in enumerate(rhs) if b)
        panels[i]["order"]="RL" if i%2==0 else "LR"
        changed=out/(tag+".mutation.json")
        tools.save(changed,obj)
        tools.invoke(cli,"check",changed,lean,["--proof",proof],require_success=False)
    print("all seven orientation changes rejected",flush=True)


def run(engine,full,solver,lean,out):
    re2=helper["engine"](engine)
    symmetries()
    for p in ([3,7,11,19,23,31] if full else [3,7,11]):
        data=field(p,re2,full)
        integral(p,*data[1:])
        if p==7 and out:
            native(engine.resolve(),solver.resolve(),lean.resolve(),out.resolve(),data)


if __name__=="__main__":
    opts=ArgumentParser(description=__doc__)
    opts.add_argument("--full",action="store_true")
    opts.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    for name in ("solver","lean","out"):
        opts.add_argument("--"+name,type=Path)
    p=opts.parse_args()
    if any([p.out,p.solver,p.lean]) and not all([p.out,p.solver,p.lean]):
        opts.error("--out, --solver, --lean must be supplied together")
    run(p.engine,p.full,p.solver,p.lean,p.out)
