"""Signed cubical orientation and a monomial example on the square complex.

python -X utf8 -IB roadmap/corners.py --engine ../RE2-alpha11
python -X utf8 -IB roadmap/corners.py --engine ../RE2-alpha11 --out ../alpha11-corners --solver PATH --lean PATH

The optional run invokes the W69 split class rules, with Lean generation.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import product, permutations, combinations
from math import prod
import json
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")

folder = Path(__file__).resolve().parent


def parity(x):
    return x.bit_count() % 2


def sign(u):
    return (-1)**sum(a > b for a,b in combinations(u,2))


def flip(x,i):
    return x ^ (1 << i)


def slot(p,i,x,y):
    # q-weight on the first arrow from y, p-weight on the other from x.
    return p[i]**((x >> i) & 1), flip(y,i)


def monomial(primes,rank):
    p,q = primes
    N=len(p)
    assert N==len(q)==5
    rr=range(1<<N)
    om=range(N)
    count=bad=0
    for i,j,x,y in product(om,om,rr,rr):
        a,u=slot(q,i,y,x)
        d,v=slot(p,j,u,y)
        d0,v0=slot(p,j,x,y)
        a0,u0=slot(q,i,v0,x)
        assert u==u0 and v==v0
        if i!=j:
            assert a*d==d0*a0
            count+=1
        else:
            assert a*d!=d0*a0
            bad+=1
    assert (count,bad)==(20480,5120)
    # Use the even-exponent word product (D4^{-1} D_i)^2 for i=0..3.
    # It returns every basis vector. Its eigenvalue depends just on x.
    data=[]
    for base in (p,q):
        eig={}
        for x in rr:
            v=Q(1)
            for i in range(4):
                v*=Q(base[i]**((x>>i)&1), base[4]**(x>>4))**2
            eig[x]=v
        assert len(set(eig.values()))==32
        # The eight sublists are indexed by parity and the first two bits.
        # The auxiliary flip factor has dimension sixteen.
        leaves={(b,j):[x for x in rr if parity(x)==b and x%4==j]
                for b,j in product(range(2), range(4))}
        table=[{k:16*sum(eig[x]**k for x in U) for k in range(8)}
               for U in leaves.values()]
        assert rank(table)==8
        trace=[16*sum(eig[x] for x in rr if parity(x)==b) for b in (0,1)]
        assert trace[0]-trace[1]==16*prod(1-a*a for a in base[:4])*(1-Q(1,base[4]**8))
        data.append(list(map(str,trace)))
        for i in om:
            for j in range(4):
                assert set(map(lambda x:flip(x,i),leaves[0,j]))==set(leaves[1,flip(j,i)%4])
                for x in leaves[0,j]:
                    for k in om:
                        if k!=i:
                            assert (base[k]**((x>>k)&1)==base[k]**((flip(x,i)>>k)&1))
    print("basis tests",count,"excluded diagonal",bad,"trace ranks 8 8",flush=True)
    return data


def present(src,omit,dimension):
    req=json.loads(src.read_bytes())
    problem=req["objects"]["problem"]
    objs,triples=[],[]
    def leaf(b,j):
        if omit is not None and b==1:
            return f"L0{flip(j,omit)%4}"
        return f"L{b}{j}"
    for b in range(2):
        add=lambda i,d: objs.append(dict(id=i,dimension=d))
        add(f"T{b}",256)
        triples.append([f"H{b}0",f"T{b}",f"H{b}1"])
        for j in range(2):
            add(f"H{b}{j}",128)
            triples.append([leaf(b,2*j),f"H{b}{j}",leaf(b,2*j+1)])
        if not b or omit is None:
            for j in range(4):
                add(leaf(b,j),64)
    def side(b):
        return ["1" if o["id"]==f"T{b}" else "0" for o in objs]
    problem.update(objects=objs,triples=triples,left=side(0),right=side(1),
                   comparison="dimension" if dimension else "presentation")
    return req

def tables(N,rank):
    # A positive cube incident to a specified vertex is determined by
    # a chain of masks. Include the empty chain only as its terminal vertex.
    om=range(N)
    whole=(1<<N)-1
    def faces(u):
        return [v for k in range(len(u)) for v in combinations(u,k)]
    def bits(m):
        return [i for i in om if m>>i&1]
    def columns(u):
        a,b=bits(u[0]),bits(whole^u[-1])
        for i,j in product(a[:-1],b[:-1]):
            yield {(i,j):1,(a[-1],j):-1,(i,b[-1]):-1,(a[-1],b[-1]):1}
    def maximal():
        for w in permutations(om):
            if w[0]<w[1] and w[-2]<w[-1]:
                masks=tuple(sum(1<<j for j in w[:i]) for i in range(2,N-1))
                yield w,masks

    cubes=set()
    for w,u in maximal():
        cubes.add(u)
        cubes.update(faces(u))
    cubes.discard(())

    def flags(u):
        yield (u,)
        for v in faces(u):
            if v:
                for f in flags(v):
                    yield (u,)+f
    def d(f,col):
        return {(f[:i]+f[i+1:],k):v*(-1)**i
                for i in range(len(f)) for k,v in col.items()}

    # Square coordinates embed every target space, including at the vertex.
    blocks=[[] for _ in range(N-2)]
    top={}
    for u in sorted(cubes):
        for f in flags(u):
            for col in columns(u):
                row=d(f,col)
                if len(f)==N-3:
                    top[f]=len(blocks[-1])
                blocks[len(f)].append(row)
    for k in range(1,len(blocks)):
        ids={}
        blocks[k]=[{ids.setdefault(r,len(ids)):n for r,n in v.items()} for v in blocks[k]]
    ranks=[0]+[rank(c) for c in blocks[1:]]
    sizes=[N*N-3*N+1]+[len(c) for c in blocks[1:]]
    hom=[s-r-a for s,r,a in zip(sizes,ranks,ranks[1:]+[0],strict=True)]
    assert hom==[0]*(len(blocks)-1)+[1]
    cycle={}
    t=N-3
    for w,u in maximal():
        for p in permutations(range(t)):
            f=tuple(tuple(r for j,r in enumerate(u) if j not in p[:i]) for i in range(t))
            j=top[f]
            assert j not in cycle
            cycle[j]=-sign(w)*sign(p)
            co=tuple(sorted((whole^a for a in u),key=int.bit_count))
            fp=tuple(tuple(whole^r for r in v[::-1]) for v in f)
            assert fp in top and fp[0]==co
            p1=tuple(t-1-i for i in p)
            w1=(w[-2],w[-1])+w[2:-2][::-1]+(w[0],w[1])
            assert sign(w1)*sign(p1)==(-1)**(N-1)*cycle[j]
            # Independent orientation at every corner.
            for v in range(1<<t):
                det=sign(p)*prod(1 if v>>j&1 else -1 for j in p)
                assert ((-1)**(N-2)*sign(w)*det==
                        (-1)**parity(v)*cycle[j])
    assert len(cycle)==sizes[-1]
    def boundary(z):
        out=Counter()
        for i,x in z.items():
            for j,y in blocks[-1][i].items():
                out[j]+=x*y
        return sum(bool(k) for k in out.values())
    assert boundary(cycle)==0
    cycle[0]*=-1
    assert boundary(cycle)==4*t
    print("N",N,"sizes",sizes,"ranks",ranks[1:],"homology",hom,
          "corrupt",boundary(cycle),flush=True)


def declarations(engine,out):
    render=runpy.run_path(str(engine/"verification/check_composition_lift.py"))["render"]
    code=["module","","public import Init","",
          "/-! Encabulator alpha.11. Decisions for the five finite additive",
          "presentations of the square-complex example. The interpretation",
          "of the named classes and the geometry are separate calculations.",
          "Replay with roadmap/corners.py. -/","",
          "@[expose] public section",""]
    for tag in ("Full","Dimension","Drop0","Drop1","Drop2"):
        proof=json.loads((out/tag/"proof.json").read_bytes())
        evidence={n["id"]:n["evidence"] for n in proof["candidate"]["nodes"]}
        source,goal=render(dict(kind="k0_comparison",ring="Z"),evidence)
        assert sha256(source.encode()).hexdigest()==proof["formal_receipt"]["proof_sha256"]
        assert goal==proof["formal_receipt"]["statement"]
        ns="BeilinsonSoule.CornerPanels."+tag
        decl=source.removeprefix("import Init\n").replace("RE2.Simultaneous",ns)
        code.extend([decl.rstrip().replace(" ∧ "," ∧\n    "),"",f"#print axioms {ns}.decision",""])
    return "\n".join(code)


def prove(engine,out,solver,lean,data):
    if not out:
        return
    out.mkdir(exist_ok=False,parents=True)
    kit=runpy.run_path(str(folder/"alpha11_panels.py"))
    save,invoke=kit["save"],kit["invoke"]
    save(out/"traces.json",data)
    cli=engine/"companions/discovery/composition.py"
    model=engine/"companions/solver/examples/composition/k0_comparison.json"
    cases=[("Full",None,False),("Dimension",None,True),
           ("Drop0",0,False),("Drop1",1,False),("Drop2",2,False)]
    for tag,i,dim in cases:
        req=present(model,i,dim)
        path,bundle=out/(tag+".request.json"),out/tag
        save(path,req)
        receipt=invoke(cli,"solve",path,lean,["--solver",solver,"--out",bundle])
        assert receipt["formal"] and receipt["objective_met"]==(tag!="Full")
        proof=bundle/"proof.json"
        assert invoke(cli,"check",path,lean,["--proof",proof])==receipt
        save(out/(tag+".receipt.json"),receipt)
        print(tag,receipt["objective_met"],flush=True)
        req["objects"]["problem"]["left"][0]="2"
        bad=out/(tag+".mutation.json")
        save(bad,req)
        print("mutation rejected",invoke(cli,"check",bad,lean,
              ["--proof",proof],require_success=False),flush=True)
    for i in (3,4):
        assert present(model,i,False)==present(model,2,False)
    src=declarations(engine,out)
    (out/"CornerPanels.lean").write_text(src,encoding="utf-8",newline="\n")
    dst=folder.parent/"lean"/"BeilinsonSoule"/"CornerPanels.lean"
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
    rank=runpy.run_path(str(folder/"split_fillings.py"))["engine"](p.engine)["rank"]
    for N in (5,6):
        tables(N,rank)
    coeff=monomial([[2,3,5,7,11],[13,17,19,23,29]],rank)
    prove(p.engine,p.out,p.solver,p.lean,coeff)
