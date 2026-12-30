"""Finite checks for FREE-PATHS §§5,8.

python -X utf8 -IB roadmap/path_cuts.py --engine ../RE2-alpha11
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(row, key, z):
    row[key] = row.get(key, 0) + z
    if not row[key]:
        del row[key]


def jets(r, d, re2):
    # The input algebra has all products of d letters zero. Arbitrary
    # supported pairings in degree d satisfy skew and the derivation rule.
    # A commutator primitive in that same algebra is necessarily zero.
    words = list(product(range(r), repeat=d))
    image = {t: {} for t in words}
    differential = {}
    for w in words:
        for i in range(1, d):
            u,v = w[:i],w[i:]
            k = u,v
            differential[k] = {}
            add(image[w], k, 1)
            add(image[v+u], k, -1)
    for u,v in differential:
        key = 0,u,v,()
        add(differential[u,v], key, 1)
        add(differential[v,u], key, 1)
        for i in range(1, len(u)):
            a,b,c = u[:i],u[i:],v
            key = 1,a,b,c
            add(differential[u,v], key, 1)
            add(differential[a,b+c], key, -1)
            add(differential[b,c+a], key, -1)
    cols = list(image.values())
    result = re2["coverage"](list(differential), cols, differential)
    expected = len(words) - len({min(w[i:]+w[:i] for i in range(d)) for w in words})
    assert result["covered"] == result["wanted"] == expected
    assert result["missing"] == result["outside"] == 0
    assert re2["coverage"](list(differential), [], differential)["missing"] == expected

    # Check d times (8) on a spanning family. No division in this check.
    for original,theta in image.items():
        def h(w):
            return sum(theta.get((w[:i],w[i:]),0) for i in range(1,d))
        if not theta:
            continue
        orbit = {original[i:]+original[:i] for i in range(d)}
        primitive = {w:h(w) for w in orbit}
        for w in orbit:
            for i in range(1,d):
                assert primitive[w]-primitive[w[i:]+w[:i]] == d*theta.get((w[:i],w[i:]),0)

    bad = [dict(t) for t in cols]
    t = next(t for t in bad if t)
    t[next(iter(t))] *= -1
    try:
        re2["coverage"](list(differential), bad, differential)
    except (ValueError, AssertionError, RuntimeError) as err:
        assert "outside the kernel" in str(err)
    else:
        raise AssertionError("corrupted commutator accepted")
    print("jets",r,d,len(differential),result["rank_W"],result["covered"],"sign rejected",flush=True)


Y,X = 0,1


@lru_cache(None)
def cyc(w):
    # The universal sign functional on cyclically reduced even words.
    if len(w)%2 or not w:
        return None,0
    for i in range(len(w)-1):
        if w[i]==w[i+1]:
            return cyc(w[:i]+w[i+2:])
    if w[0]==w[-1]:
        k,v = cyc(w[1:-1])
        return k,-v
    opts = [w[i:]+w[:i] for i in range(len(w))]
    low = min(opts)
    signs = {(-1)**i for i,t in enumerate(opts) if t==low}
    if len(signs)==2:
        return None,0
    return low,signs.pop()


@lru_cache(None)
def h(start,w):
    # Erase X in the based filling and read the appropriate vertex.
    k,v = cyc(tuple(i for i in w if i!=X))
    return k,(-1)**start*v


@lru_cache(None)
def t(i,p):
    if i==Y:
        return {}
    a = tuple(j for j in p if j!=Y)
    if len(a)%2==0:
        return {}
    sums = {}
    for sign,(k,v) in [(1,h(0,(i,)+a)),(-1,h(1,a+(i,)))]:
        add(sums,k,sign*v)
    if i!=X:
        assert not sums
    return sums


def B(w):
    total = {}
    for j,i in enumerate(w):
        p = w[j+1:]+w[:j]
        if j%2:
            p = (i,)+p+(i,)
        for k,v in t(i,p).items():
            add(total,k,(-1)**j*v)
    return total


def test(maximum):
    for d in range(2, maximum+1, 2):
        hit, wrong, types = 0,0,set()
        for w in product(range(5), repeat=d):
            true = B(w)
            u = tuple(i for i in w if i>1)
            v = tuple(i for i in w if i<=1)
            k,c = cyc(u)
            m = v[::2].count(X)-v[1::2].count(X)
            assert true == ({k:2*c*m} if c and m and m%2==0 else {})
            wrong += bool(c and m%2)
            if true:
                hit += 1
                types.add(k)
        print("cuts",d,5**d,"nonzero",hit,"types",len(types),"wrong parity",wrong,flush=True)
        if d>=6:
            assert hit and wrong
        t.cache_clear()


if __name__ == "__main__":
    opts = ArgumentParser(description=__doc__)
    opts.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    p = opts.parse_args()
    helper=runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))
    re2=helper["engine"](p.engine)
    for r,top in [(2,8),(3,5),(4,4)]:
        for d in range(2,top+1):
            jets(r,d,re2)
    test(8)
