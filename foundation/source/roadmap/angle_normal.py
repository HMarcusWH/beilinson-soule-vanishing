"""Exact angular descent. See ANGLE-NORMAL.md.

python -X utf8 -IB roadmap/angle_normal.py --engine ../RE2-alpha11
Add --solver PATH --lean PATH --out FRESH for the all-cutoffs sweep proof.
"""
from argparse import ArgumentParser
from collections import defaultdict
from copy import deepcopy
from functools import lru_cache
from itertools import combinations, product, combinations_with_replacement
from pathlib import Path
import json
import runpy
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")


def add_row(r, v, s=1):
    for k, a in v.items():
        r[k] += a*s
        if not r[k]:
            del r[k]


def finite(ns, rank):
    points = tuple(product(*(range(n) for n in ns)))

    @lru_cache(None)
    def sub(x, y):
        return tuple((a-b) % n for a, b, n in zip(x,y,ns,strict=True))

    minus = {x:sub(points[0],x) for x in points}
    base = {x:min(x,minus[x]) for x in points}
    sign = {x:int(x<minus[x])-int(x>minus[x]) for x in points}
    odd = tuple(x for x in points if sign[x]==1)
    cols = list((x,y,z) for x in odd for y,z in combinations_with_replacement(odd,2))

    # Coordinate columns in the space of H functions.
    total, gauges = defaultdict(dict), defaultdict(lambda:defaultdict(int))
    for j,(x,y,z) in enumerate(cols):
        total[tuple(sorted((x,y,z)))][j] = 1
        gauges[x,base[sub(y,minus[z])]][j] += 1
        gauges[x,base[sub(y,z)]][j] -= 1
    t = list(total.values())
    g = [dict((j,v) for j,v in m.items() if v) for m in gauges.values()]
    ix = {a:i for i,a in enumerate(cols)}

    @lru_cache(None)
    def val(x,y,z):
        s = sign[x]*sign[y]*sign[z]
        if not s:
            return {}
        a,b = sorted((base[y],base[z]))
        return {ix[base[x],a,b]:s}

    @lru_cache(None)
    def face(x,y,z,w):
        r = defaultdict(int)
        add_row(r,val(x,y,sub(w,z)))
        add_row(r,val(x,z,sub(w,y)),-1)
        add_row(r,val(x,w,sub(z,y)))
        return r

    def pairing(r,v):
        return sum(a*v.get(i,0) for i,a in r.items())

    fs = []
    bad = False
    for x,y,z,w in combinations(points,4):
        r = defaultdict(int)
        add_row(r,face(x,y,z,w))
        add_row(r,face(y,x,z,w),-1)
        add_row(r,face(z,x,y,w))
        add_row(r,face(w,x,y,z),-1)
        if not r:
            continue
        assert all(not pairing(r,v) for v in t+g)
        if not bad:
            copy = r.copy()
            add_row(copy,face(w,x,y,z),2)
            bad = any(pairing(copy,v) for v in t+g)
        fs.append(r)
    a, b, c, d = [rank(x) for x in (t,g,t+g,fs)]
    assert c+d == len(cols) and a == len(t) and bad
    print("group",ns,"variables",len(cols),"symmetric",a,"gauge",b,
          "joint",c,"faces",d,"overlap",a+b-c,"sign mutation rejected",flush=True)


def split(ns):
    # Check every halving and all adjacent transpositions independently.
    T = tuple(product(*(range(n) for n in ns)))
    def sum3(a,b,c):
        return tuple((x+y+z)%n for x,y,z,n in zip(a,b,c,ns,strict=True))
    neg = {x:tuple((-u)%n for u,n in zip(x,ns,strict=True)) for x in T}
    tors = [x for x in T if neg[x] == x]
    groups = defaultdict(list)
    for x,y,z in product(T,repeat=3):
        q = (sum3(x,y,z), sum3(x,neg[y],neg[z]),
             sum3(neg[x],y,neg[z]),sum3(neg[x],neg[y],z))
        groups[q].append((x,y,z))
    for a,data in groups.items():
        assert len(data)==len(tors)**2
        x,y,z = data[0]
        rs = set((sum3(x,i,T[0]),sum3(y,j,T[0]),sum3(z,i,j))
                 for i,j in product(tors,repeat=2))
        assert set(data)==rs
        for i,v in enumerate(((x,neg[z],neg[y]),(y,x,z),(x,z,y))):
            b = list(a)
            b[i],b[i+1] = b[i+1],b[i]
            assert v in groups[tuple(b)]
        if a[0]==neg[a[1]]:
            assert x in tors
    print("halving",ns,"quadruples",len(groups),"lifts each",len(tors)**2,flush=True)


def sweep(engine, solver, lean, out):
    sys.path.insert(0,str(Path(__file__).parent.resolve()))
    import alpha11_panels as alpha
    out.mkdir(exist_ok=False, parents=True)
    obj = json.loads((engine/"companions/solver/examples/composition/countable_sweep.json").read_bytes())
    # d b (n) = b(n) - b(n//2) except at n=0.
    obj["objects"]["problem"].update(divisor=2,diagonal="1",slope="0",offset="1")
    cli = engine/"companions/discovery/composition.py"
    for a,tag in (("1","primitive"),("2","nonunit")):
        req = out/(tag+".request.json")
        obj["objects"]["problem"]["diagonal"] = a
        alpha.save(req,obj)
        receipt = alpha.invoke(cli,"solve",req,lean,["--solver",solver,"--out",out/tag])
        proof = out/tag/"proof.json"
        assert receipt["formal"] and receipt["objective_met"]==(a=="1")
        assert alpha.invoke(cli,"check",req,lean,["--proof",proof])==receipt
        alpha.save(out/(tag+".receipt.json"),receipt)
        print(tag,receipt["conclusion"],flush=True)
        wrong = deepcopy(obj)
        wrong["objects"]["problem"]["offset"] = "0"
        changed = out/(tag+".altered.json")
        alpha.save(changed,wrong)
        alpha.invoke(cli,"check",changed,lean,["--proof",proof],require_success=False)
    print("changed lags rejected",flush=True)


if __name__=="__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--engine", type=Path, default=Path("../RE2-alpha11"))
    for name in ("solver","lean","out"):
        arg.add_argument("--"+name,type=Path)
    opt = arg.parse_args()
    engine = runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))["engine"]
    rank = engine(opt.engine)["rank"]
    for ns in [(7,),(11,),(12,),(3,3),(4,4),(2,6),(15,)]:
        finite(ns,rank)
    for ns in [(9,),(6,),(8,4),(6,6)]:
        split(ns)
    if opt.out:
        assert opt.solver and opt.lean
        sweep(opt.engine.resolve(),opt.solver.resolve(),opt.lean.resolve(),opt.out.resolve())
    print("ok angle normalization")
