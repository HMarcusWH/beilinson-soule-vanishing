"""Hankel ranks of one-face lifts on a cyclic group.

python -X utf8 -IB roadmap/hankel_lifts.py --engine ../RE2-alpha11
Add --solver EXE --lean LEAN --out NEW_DIR to replay the integral cases.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from fractions import Fraction as Q
import json
import math
import runpy
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

here = Path(__file__).parent
helper = runpy.run_path(str(here/"split_fillings.py"))


def sign(m,i):
    a,b=i%m,(-i)%m
    return (min(a,b),int(a<b)-int(a>b))


def triples(m):
    return [(x,y) for x,y in product(range(m),repeat=2) if (x,y)<(-x%m,-y%m)]


def column(m,x,y):
    # Face order old, omit X, omit Y.
    return {(k,i):s for k,a in enumerate((x,y,y-x)) for i,s in [sign(m,a)] if s}


def result(m,h):
    ans=Counter()
    for (x,y),z in h.items():
        for k,b in column(m,x,y).items():
            ans[k]+=z*b
    return {k:b for k,b in ans.items() if b}


def binary(m):
    # Add a+b by the list (0,a,a+b) and two corrections.
    # Work in exponents of a primitive m-th root.
    t=m//math.gcd(2,m)
    out=Counter()
    def tri(a,b):
        for x,y,k in [(a,a+b,1),(a+b,a+b,-1),(-b,0,-1)]:
            p=(x%m,y%m)
            q=(-x%m,-y%m)
            if p!=q:
                out[min(p,q)]+=k*(1 if p<q else -1)
    n=1
    for bit in bin(t)[3:]:
        out=Counter({k:2*z for k,z in out.items()})
        tri(n,n)
        n*=2
        if bit=="1":
            tri(n,1)
            n+=1
    out={k:z for k,z in out.items() if z}
    assert n==t and result(m,out)=={(0,1):t}
    assert len(out)<=6*(t.bit_length()-1)
    return out


def exact(m,re2):
    target={(0,1):1}
    T=triples(m)
    A=[column(m,*t) for t in T]
    assert all(v for v in A)
    for k in range(1,len(binary(m))+1):
        for J in combinations(range(len(T)),k):
            if not any((0,1) in A[i] for i in J):
                continue
            c=re2["_solve"]([A[i] for i in J],target)
            if c is None:
                continue
            y={T[J[j]]:v for j,v in c.items() if v}
            assert result(m,y)==target and len(y)==k
            return y
    raise AssertionError(m)


def detmax(j):
    # Maximal determinant for entries in [-1,1] in sizes at most four.
    vals = [1]
    for k in range(1,j+1):
        def det(A):
            if len(A)==1:
                return A[0][0]
            return sum((-1)**i*a*det([row[:i]+row[i+1:] for row in A[1:]])
                       for i,a in enumerate(A[0]))
        # Normalize the first row and first column.
        vals.append(max(abs(det([[1]*k]+[[1]+list(z[i*(k-1):(i+1)*(k-1)])
                         for i in range(k-1)])) for z in product((-1,1),repeat=(k-1)**2)))
    return vals


def hankel(m,h,re2):
    # A nonzero minor after specialization certifies the same minor
    # over the cyclotomic integers with the denominators inverted.
    p=65521
    assert all(p%d for d in range(2,math.isqrt(p)+1)) and (p-1)%m==0
    z=next(i for i in range(2,p) if pow(i,m,p)==1 and
           all(pow(i,k,p)!=1 for k in range(1,m)))
    rank=4*len(h)
    wt=[c.numerator*pow(c.denominator,-1,p)%p for c in h.values()]
    assert all(wt)
    indices=[(0,x,y) for x,y in h]

    def word(w):
        par=len(w)%2
        out=[]
        for a in indices:
            e=sum((-1)**i*a[b] for i,b in enumerate(w))
            t,s=pow(z,e%m,p),pow(z,-e%m,p)
            out.extend((0,t,s,0) if par else (t,0,0,s))
        return out

    def trace(w):
        c=word(w)
        return sum(b*(c[4*i]-c[4*i+3]) for i,b in enumerate(wt))%p

    def add(B,row):
        r=list(row)
        for i,b in B.items():
            f=r[i]
            if f:
                r=[(v-f*u)%p for u,v in zip(b,r,strict=True)]
        if any(r):
            j=next(i for i,v in enumerate(r) if v)
            B[j]=[v*pow(r[j],-1,p)%p for v in r]
            return True
        return False

    QW=[()]
    S=[]
    B={}
    for w in QW:
        if add(B,word(w)):
            S.append(w)
            QW.extend(w+(i,) for i in range(3))
    assert len(S)==rank
    A=[[trace(u+v) for v in S] for u in S]
    assert all(A[i][j]==(-A[j][i] if len(S[i])%2 else A[j][i])%p
               for i in range(rank) for j in range(rank))
    D={}
    assert all(add(D,r) for r in A)
    assert re2["rank"]([dict(enumerate(r)) for r in A])==rank
    return dict(order=m,root=z,prime=p,rank=rank,words=S,matrix=A,
                lift=[[x,y,str(h[x,y])] for x,y in h])


def native(engine,solver,lean,out,certs):
    sys.path.insert(0,str(here))
    import alpha11_panels as tools
    out.mkdir(exist_ok=False,parents=True)
    cli=engine/"companions/discovery/composition.py"
    tools.save(out/"minors.json",certs)
    for m in [3,4,5,6]:
        t=m//math.gcd(m,2)
        T=triples(m)
        C=[column(m,*a) for a in T]
        rows=sorted(set().union(*C))
        for scale in [1,t]:
            tag=f"m{m}-x{scale}"
            req=out/(tag+".request.json")
            obj=json.loads((engine/"companions/solver/examples/composition/joint_tensor_lift.json").read_bytes())
            prob=obj["objects"]["problem"]
            prob.update(ring="Z",left=[dict(id="orientation",degree=1,order="0")],
                right=[dict(id=f"x{x}y{y}",degree=1,order="0") for x,y in T])
            panels=[]
            for i,k in rows:
                s=(-1)**i
                panels.append(dict(id=f"face{i}row{k}",order="LR" if s==1 else "RL",
                    coefficients=[str(s*c.get((i,k),0)) for c in C],
                    rhs=str(scale*int((i,k)==(0,1))),modulus="0"))
            prob["panels"]=panels
            tools.save(req,obj)
            receipt=tools.invoke(cli,"solve",req,lean,["--solver",solver,"--out",out/tag])
            proof=out/tag/"proof.json"
            assert receipt["formal"] and receipt["objective_met"]==(scale==t)
            assert tools.invoke(cli,"check",req,lean,["--proof",proof])==receipt
            tools.save(out/(tag+".receipt.json"),receipt)
            ans=receipt["conclusion"]["decision"]
            if scale==t:
                weights=list(map(int,ans["numerators"]))
                assert result(m,dict(zip(T,weights,strict=True)))=={(0,1):scale}
            print(tag,ans,flush=True)
            panels[0]["order"]="RL"
            changed=out/(tag+".mutation.json")
            tools.save(changed,obj)
            tools.invoke(cli,"check",changed,lean,["--proof",proof],require_success=False)
    print("all eight orientation changes rejected",flush=True)


def run(engine,solver,lean,out):
    re2=helper["engine"](engine)
    assert detmax(4)==[1,1,2,4,16]
    for m in range(3,1025):
        binary(m)
    print("binary lifts verified for orders 3..1024",flush=True)
    certs=[]
    for m,cost in enumerate([3,2,4,3,5,4],3):
        h=exact(m,re2)
        assert len(h)==cost
        data=hankel(m,h,re2)
        certs.append(data)
        print(m,"rank",data["rank"],"max word",max(map(len,data["words"])),data["lift"],flush=True)
    if out:
        native(engine.resolve(),solver.resolve(),lean.resolve(),out.resolve(),certs)


if __name__=="__main__":
    opts=ArgumentParser(description=__doc__)
    opts.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    for name in ("solver","lean","out"):
        opts.add_argument("--"+name,type=Path)
    p=opts.parse_args()
    if any([p.out,p.solver,p.lean]) and not all([p.out,p.solver,p.lean]):
        opts.error("--out, --solver, --lean must be supplied together")
    run(p.engine,p.solver,p.lean,p.out)
