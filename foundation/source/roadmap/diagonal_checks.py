"""Audit the two diagonal sign computations and finite coefficient systems.

python -X utf8 -IB roadmap/diagonal_checks.py
python -X utf8 -IB roadmap/diagonal_checks.py --full --engine ../RE2-alpha11

The rational test evaluates exterior products in the free space on primes,
retaining each oriented pair separately. The finite-group tests check
IDENTIFY-PERIOD.md with all arguments admitted. They do not model the
Zariski-open and extension arguments in that proof.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")


def parity(perm):
    return (-1)**sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])


def log(t):
    out = Counter()
    for n,s in ((t.numerator,1),(t.denominator,-1)):
        n = abs(n)
        assert n
        i = 2
        while i*i <= n:
            while n%i==0:
                out[i] += s
                n //= i
            i += 1
        if n>1:
            out[n] += s
    return out


def wedge(out,key,r,s,sign):
    for p,a in log(r).items():
        for q,b in log(s).items():
            if p!=q:
                out[(key,min(p,q),max(p,q))] += a*b*sign*(1 if p<q else -1)


def diagonal(t):
    direct,face,wrong = Counter(),Counter(),Counter()
    for a,b,c,d in permutations(range(4)):
        s = parity((a,b,c,d))
        if a>b:
            continue
        def term(Y):
            y = {j:1/(Y[j]-Y[a]) for j in (b,c,d)}
            r = (y[d]-y[b])/(y[c]-y[b])
            return r, y[b]/(y[c]-y[b])
        R,V = term(t)
        RR,VV = term([1/u for u in t])
        u = (t[b]-t[c])/(t[a]-t[c])
        v = (t[c]-t[a])/(t[b]-t[a])
        w = (t[a]-t[b])/(t[c]-t[b])
        assert (v,w)==(1/(1-u),1-1/u)
        assert RR==R and VV/V==t[b]/t[a]
        assert R==(t[b]-t[d])/(t[a]-t[d])/u
        # The two choices of distinguished endpoint agree. Count each
        # unordered pair once on each of its adjacent triangle faces.
        wedge(direct,(a,b),R,VV/V,s)
        wedge(face,(a,b),u,u*t[a]/t[b],2*s)
        wedge(wrong,(a,b),u,u*t[a]/t[b],-2*s if (a,b)==(0,1) else 2*s)
    # direct sums over both c,d orderings. face has the doubled coefficient.
    clean = lambda x:{k:v for k,v in x.items() if v}
    assert clean(direct)==clean(face) and clean(wrong)!=clean(face)
    return len(clean(face))


def flip_formula(n=12):
    x = n//2
    # The potential on a position r minus its inverse is formal.
    def sym(r):
        r = r%n
        t = (-r)%n
        return {r:1,t:-1} if r!=t else {}
    def B(u,v,p):
        c = Counter()
        for arg,s in [(p-u-v,1),(p-x-v,1),(p-u,-1),(p-x,-1)]:
            for k,t in sym(arg).items():
                c[k] += s*t
        return c
    def beta(i,j,k,p):
        a = B(i-x,j-x,p)
        a.subtract(B(i-x,k-x,p))
        return a
    for i,j,k,p in product(range(n),repeat=4):
        a = beta(i,j,k,p)
        assert a==beta(i,j,k,i+j+k-p)
        assert a==beta(-i,j-i,k-i,p-2*i)
        a.update(beta(j,k,i,p))
        a.update(beta(k,i,j,p))
        assert not any(a.values())
    return n**4

def finite(mods,checker):
    T = list(product(*[range(n) for n in mods]))
    x = tuple(n//2 if i==0 else 0 for i,n in enumerate(mods))
    def add(a,b):
        return tuple((i+j)%n for i,j,n in zip(a,b,mods,strict=True))
    def neg(a):
        return tuple((-i)%n for i,n in zip(a,mods,strict=True))
    sub = lambda a,b:add(a,neg(b))
    keys = list(product(T,repeat=3))
    mat = {k:{} for k in keys}
    N = 0

    def impose(*terms):
        nonlocal N
        c = Counter()
        for v,k in terms:
            c[k] += v
        if any(c.values()):
            for k,v in c.items():
                if v:
                    mat[k][N] = v
            N += 1
    for u,v,p in keys:
        impose((1,(u,v,p)),(1,(neg(u),neg(v),neg(p))))
        impose((1,(u,v,p)),(-1,(u,v,sub(add(add(u,v),x),p))))
        for w in T:
            if v<w:
                impose((1,(u,v,p)),(-1,(u,v,sub(p,w))),(-1,(u,w,p)),(1,(u,w,sub(p,v))))
            if u<v<w:
                impose((1,(u,v,p)),(-1,(u,w,p)),(1,(v,w,p)),(-1,(v,u,p)),
                       (1,(w,u,p)),(-1,(w,v,p)))
    # Constant terms are a symmetric array and a vertex difference,
    # projected to the odd part. The other columns are odd point potentials.
    cols = {}
    for u,v,p in keys:
        c = Counter()
        for a,b,s in [(u,v,1),(neg(u),neg(v),-1)]:
            c["sym",min(a,b),max(a,b)] += s
            c["vertex",a] += s
            c["vertex",b] -= s
        for a,s in [(sub(sub(p,u),v),1),(sub(sub(p,x),v),1),(sub(p,u),-1),(sub(p,x),-1)]:
            c["point",a] += s
            c["point",neg(a)] -= s
        for k,r in c.items():
            if r:
                cols.setdefault(k,{})[u,v,p] = r
    cert = checker["coverage"](keys,list(cols.values()),mat)
    assert cert["missing"]==0 and cert["rank_W"]+cert["rank_A"]==len(keys)
    return mods,len(keys),N,cert["rank_W"],cert["rank_A"]


if __name__=="__main__":
    opts = ArgumentParser(description=__doc__)
    opts.add_argument("--full",action="store_true")
    opts.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    args = opts.parse_args()
    print("formal pair coordinates",diagonal(list(map(Q,[3,10,23,41]))),flush=True)
    print("period tests",flip_formula(12 if args.full else 6),flush=True)
    if args.full:
        f=runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))
        checker=f["engine"](args.engine)
        for group in ((4,),(6,),(2,3),(8,),(4,2),(2,2,2)):
            print("group variables equations rank kernel",finite(group,checker),flush=True)
