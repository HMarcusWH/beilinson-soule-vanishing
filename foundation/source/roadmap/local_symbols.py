"""Face-compatible substitutions and an independent completion control.

python -X utf8 -IB roadmap/local_symbols.py --engine ../RE2-alpha11
Add --solver EXE --lean LEAN --out DIR for the W64/W65 certificates.
"""
from argparse import ArgumentParser
from pathlib import Path
import math
import json
import runpy
import sys
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions")

here=Path(__file__).parent
helper=runpy.run_path(str(here/"split_fillings.py"))


def exponents(n,r):
    if n==1:
        yield (r,)
    else:
        for i in range(r+1):
            for v in exponents(n-1,r-i):
                yield (i,)+v


def distribute(n,b):
    # Compute H_i in the ordinary monomial basis.
    r=n*(b-1)+1
    H=[{} for _ in range(n)]
    for v in exponents(n,r):
        j=next(i for i,e in enumerate(v) if e>=b)
        a=list(v)
        a[j]-=b
        H[j][tuple(a)]=math.factorial(r)//math.prod(map(math.factorial,v))
    assert tuple([b-1]*n) in set(exponents(n,r-1))
    rebuilt={}
    for i,block in enumerate(H):
        for v,c in block.items():
            a=list(v)
            a[i]+=b
            w=tuple(a)
            rebuilt[w]=rebuilt.get(w,0)+c
    assert len(rebuilt)==math.comb(r+n-1,r)
    assert sum(rebuilt.values())==n**r
    for v,c in rebuilt.items():
        assert sum(v)==r and c*math.prod(map(math.factorial,v))==math.factorial(r)
    return r,H,rebuilt


def root_lift(f,r):
    T=f.gens[0]
    g=sp.Poly(T,T,domain=f.domain)
    inv=f.diff().invert(f)
    for a in range(1,r):
        q=f.compose(g).exquo(f**a)
        g+=(-q*inv).rem(f)*f**a
    assert (g-sp.Poly(T,T,domain=f.domain)).rem(f).is_zero
    assert g.degree()<f.degree()*r or r==1
    return g,f.compose(g).exquo(f**r)


def checks(engine):
    rank=helper["engine"](engine)["rank"]
    T,X=sp.symbols("T X")
    tests=[sp.Poly(T**2-(X**3-X+1),T,domain=sp.QQ.frac_field(X)),
           sp.Poly(T**3-T-X,T,domain=sp.QQ.frac_field(X)),
           sp.Poly(T**2+T+1,T,modulus=2),
           sp.Poly(T**2+1,T,modulus=3)]
    for n,b in ((2,2),(3,2),(3,4),(4,3),(5,3),(6,2)):
        r,H,coeff=distribute(n,b)
        assert rank(H)>=1
        print("parameters",n,"depth",b,"power",r,"terms",len(coeff),flush=True)
        for t,f in enumerate(tests):
            if t==1 and r>5:
                continue
            g,c=root_lift(f,r)
            assert f.compose(g)==c*(f**r)
            assert not (c*f**r)==(c*f**(r+1))
            if n==3 and b==2 and t==0:
                u,v,w=sp.symbols("u v w")
                images=[sum(d*u**a*v**b0*w**c0 for (a,b0,c0),d in block.items())*
                        c.as_expr()*value**b for value,block in zip((u,v,w),H,strict=True)]
                assert sp.cancel(sum(images).subs(w,f.as_expr()-u-v)-f.compose(g).as_expr())==0
                print("elliptic g =",g.as_expr(),flush=True)
    print("all root lifts and product identities verified",flush=True)

def native(engine,solver,lean,out):
    sys.path.insert(0,str(here))
    import alpha11_panels as tools
    cli=engine/"companions/discovery/composition.py"
    out.mkdir(exist_ok=False,parents=True)
    for mode in ("completion","direct_sum"):
        template="contracted_convergence" if mode=="completion" else "causal_complex"
        obj=json.loads((engine/f"companions/solver/examples/composition/{template}.json").read_bytes())
        prob=dict(kind="causal_complex",assembly=mode,cells=[[1,1,1]],
            bands=[[["1","0"],["0","1"]],[["-1","0"],["0","0"]]],objective="strong")
        if mode=="direct_sum":
            prob["objective"]="compression"
            obj["objects"]["subject"]=prob
        else:
            obj["objects"]["problem"]["source"]=prob
        req=out/(mode+".request.json")
        tools.save(req,obj)
        receipt=tools.invoke(cli,"solve",req,lean,["--solver",solver,"--out",out/mode])
        proof=out/mode/"proof.json"
        print(mode,str(receipt)[:520],flush=True)
        assert receipt["formal"]==(mode=="completion") and receipt["objective_met"]==(mode=="completion")
        assert tools.invoke(cli,"check",req,lean,["--proof",proof])==receipt
        tools.save(out/(mode+".receipt.json"),receipt)
        prob["assembly"]="direct_sum" if mode=="completion" else "completion"
        changed=out/(mode+".mutation.json")
        tools.save(changed,obj)
        tools.invoke(cli,"check",changed,lean,["--proof",proof],require_success=False)
        print(mode,"reassembly rejected",flush=True)


if __name__=="__main__":
    opts=ArgumentParser(description=__doc__)
    opts.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    for name in ("solver","lean","out"):
        opts.add_argument("--"+name,type=Path)
    p=opts.parse_args()
    if any([p.out,p.solver,p.lean]) and not all([p.out,p.solver,p.lean]):
        opts.error("--out, --solver, --lean must be supplied together")
    checks(p.engine)
    if p.out:
        native(p.engine.resolve(),p.solver.resolve(),p.lean.resolve(),p.out.resolve())
