"""Signed stable sorts, doubled words and finite tests in UNSHUFFLE.md.

Run with python -X utf8 -IB roadmap/unshuffle.py --engine ../RE2-alpha11
"""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import product, permutations
from math import comb
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")

word_check = runpy.run_path(str(Path(__file__).with_name("path_cuts.py")))
cyc = word_check["cyc"]


def parity(p):
    return (-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])


def clean(out):
    return {k:z for k,z in out.items() if z}


@lru_cache(None)
def colors(d,r):
    # Collapse identical stable sorts before evaluating any letters.
    out = Counter()
    for c in product(range(r),repeat=d):
        p = tuple(sorted(range(d),key=c.__getitem__))
        out[p] += parity(p)
    for p,z in out.items():
        desc = sum(i>j for i,j in zip(p,p[1:]))
        assert z == parity(p)*comb(r+d-1-desc,d)
    return list(out.items())


def shuffled(w,r,reduce):
    out = Counter()
    for p,z in colors(len(w),r):
        a,b = reduce(tuple(w[i] for i in p))
        if b:
            out[a] += z*b
    return clean(out)


def stable(w,r):
    # Coefficients in the basis of binomial polynomials by nonempty blocks.
    d = len(w)
    out = [Counter() for _ in range(d+1)]
    for p in permutations(range(d)):
        desc = sum(i>j for i,j in zip(p,p[1:]))
        t = tuple(w[i] for i in p)
        b = parity(p)
        for k in range(desc+1,d+1):
            out[k][t] += b*comb(d-1-desc,k-1-desc)
    out = list(map(clean,out))
    cap = (len(set(w))+d)//2
    assert all(not c for c in out[cap+1:])
    for s in range(1,r+1):
        col = Counter()
        for k,c in enumerate(out):
            for t,v in c.items():
                col[t] += comb(s,k)*v
        assert clean(col) == shuffled(w,s,lambda u:(u,1))
    print("blocks",w,"bound",cap,"exact",max(k for k,c in enumerate(out) if c))


def compose(A,B):
    C = {}
    for w,col in B.items():
        c = Counter()
        for t,z in col.items():
            for u,y in A[t].items():
                c[u] += z*y
        C[w] = clean(c)
    return C


def canonical(w):
    code = {}
    for x in w:
        if x not in code:
            code[x] = len(code)
    return tuple(map(code.__getitem__,w)),parity(tuple(code))


@lru_cache(maxsize=500000)
def alt(n,w):
    w,c = cyc(w)
    if not c or len(set(w))!=n:
        return None,0
    opts = [canonical(w[i:]+w[:i]) for i in range(len(w))]
    u = min(x for x,b in opts)
    signs = {(-1)**i*b for i,(x,b) in enumerate(opts) if x==u}
    if len(signs)==2:
        return None,0
    return u,c*signs.pop()


def restricted(d,n):
    # Words with first appearances in ascending order.
    def rec(w,k):
        if len(w)==d:
            if k==n:
                yield w
        elif k+d-len(w)>=n:
            for x in range(min(n,k+1)):
                if not w or x!=w[-1]:
                    yield from rec(w+(x,),max(k,x+1))
    yield from rec((),0)


def weights(n,cut,alternating,rank):
    reduce = (lambda w: alt(n,w)) if alternating else cyc
    data = restricted if alternating else lambda d,n:product(range(n),repeat=d)
    W = sorted({t for d in range(2,cut+1,2) for w in data(d,n) for t,z in [reduce(w)] if z})
    top = cut//2
    assert all(reduce(t)==(t,1) for t in W)
    mats = {}
    for r in (2,3):
        mats[r] = {w:{t:z*r**(top-len(w)//2) for t,z in shuffled(w,r,reduce).items()} for w in W}
        assert all(t in mats[r] for col in mats[r].values() for t in col)
    assert compose(mats[2],mats[3]) == compose(mats[3],mats[2])
    if cut<=6:
        assert compose(mats[2],mats[3]) == {
            w:{t:z*6**(top-len(w)//2) for t,z in shuffled(w,6,reduce).items()} for w in W}
    def nullity(q,which):
        cols = []
        for w in W:
            c = {}
            for r in which:
                c.update({(r,t):v for t,v in mats[r][w].items()})
                c[r,w] = c.get((r,w),0)-r**(q+top)
            cols.append(clean(c))
        return len(W)-rank(cols)
    dims = {j:nullity(j,[2,3]) for j in range(1-top,n//2+1)}
    assert sum(dims.values())==len(W)
    if W:
        assert nullity(1+n//2,[2])==0
        assert any(nullity(q,[2,3]) for q in dims)
    print("common eigenspaces","alternating full" if alternating else "all",
          n,cut,len(W),dims,flush=True)
    return W

def mixed(w,mask,bad=False):
    # Coefficients in Q times one common power of i. The odd part must vanish.
    L = sum(i not in mask for i in w)
    P = len(w)-L
    if L%2:
        return {}
    out = Counter()
    for assignment in product((0,1), repeat=L):
        x,y = (),()
        sign = (-1)**(P//2)
        it = iter(assignment)
        for i in w:
            b = 2 if i in mask else next(it)
            if b!=1:
                if not bad and len(y)%2:
                    sign = -sign
                x += (i,)
            if b:
                y += (i,)
        u,v = cyc(x+y)
        if v:
            out[u] += sign*v
    return clean(out)


def verify_mixed(d):
    # Normalize to the same denominator 2^(d//2) even on shorter words.
    total = wrong = 0
    for m in range(8):
        mask = {x for x in range(3) if (m>>x)&1}
        def normalized(w,bad=False):
            z = 2**(d//2-sum(i not in mask for i in w)//2)
            return {k:z*v for k,v in mixed(w,mask,bad).items()}
        for n in range(d+1):
            for w in product(range(3),repeat=n):
                total += 1
                u,v = cyc(w)
                val = normalized(w)
                if n%2:
                    assert not val
                assert val == ({k:v*b for k,b in normalized(u).items()} if v else {})
                if m==7:
                    a,b = cyc(w+w)
                    assert val==({a:b*2**(d//2)} if b else {})
                if m==0 and n%2==0:
                    assert val=={k:b*2**((d-n)//2) for k,b in shuffled(w,2,cyc).items()}
                if m==0:
                    bad=normalized(w,True)
                    wrong += bad != ({k:v*b for k,b in normalized(u,True).items()} if v else {})
    assert wrong
    print("mixed",d,total,"incorrect sign fails",wrong,flush=True)


def mm(x,y):
    a,b,c,d=x
    l,m,n,p=y
    return (a*l+b*n,a*m+b*p,c*l+d*n,c*m+d*p)


def inv(x):
    a,b,c,d=x
    return d,-b,-c,a


def trace(system,w):
    if len(w)%2:
        return 0
    x=y=(1,0,0,1)
    for i in w:
        x,y=mm(x,system[i]),mm(y,inv(system[i]))
        x,y=y,x
    return x[0]+x[3]-y[0]-y[3]


def spin(W):
    G = ((1,0,0,1),(1,3,0,1),(1,0,-2,1),(2,3,1,2),(3,2,1,1))
    assert all(a*d-b*c==1 for a,b,c,d in G)
    assert abs(trace(G,(0,1,2,4)))>0
    hit=total=0
    for w in W:
        f=trace(G,w)
        for r in (2,3,4):
            q=shuffled(w,r,cyc)
            assert sum(b*trace(G,t) for t,b in q.items())==r**(len(w)//2+2)*f
            total+=1
            hit+=bool(f)
    print("SL2",total,"nonzero",hit,flush=True)
    assert hit


def hankel(rank):
    # Values of the cone on row (Xy)^i, column (yX)^j u.
    # Choose the old cyclic orbit functional with u=(0 1 2 3).
    u=(0,1,2,3)
    assert cyc(u)==(u,1)
    for n in [8,20,40]:
        for y in (1,3):
            cols=[]
            for j in range(n):
                col={}
                for i in range(n):
                    t,c=cyc((4,y)*i+(y,4)*j+u)
                    if c and 4 not in t and t==u:
                        col[i]=c
                assert col=={j:1}
                cols.append(col)
            assert rank(cols)==n
        print("cone ranks",n,"both end letters",flush=True)


if __name__=="__main__":
    a=ArgumentParser(description=__doc__)
    a.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    opt=a.parse_args()
    helper=runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))
    rank=helper["engine"](opt.engine)["rank"]
    for w,r in [((0,1,2,3,4,0),4),((0,1,2,0,3,1,2,3),3),((0,1,2,3,4,5),4)]:
        stable(w,r)
    verify_mixed(7)
    hankel(rank)
    for n,d in ((2,8),(3,8),(4,6)):
        weights(n,d,False,rank)
    for n,d in ((4,8),(5,8),(6,8),(7,8)):
        weights(n,d,True,rank)
    spin(list(restricted(6,5))+[(0,1,2,4),(1,0,2,4)])
