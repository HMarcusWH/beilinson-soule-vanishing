"""Recompute the affine lift after each of all 720 sextuple reorderings.
The coordinate pair recovered by Proposition 2.1 is interpolated linearly.
Each slope ratio c becomes epsilon(1-T+cT). Inverting all coordinates
inverts these slope lifts. Integer indices are only for exact factor interning.
"""
from fractions import Fraction as Q
from itertools import permutations, combinations
from collections import defaultdict, Counter
import csv
from residual import rows, inverse, endpoint, put
from obstructions import group_key
if not __debug__: raise RuntimeError("Run without -O")

def config(p,q):
    u,v=p;w,z=q
    a,b,c,d,e=w/u,(1-w)/(1-u),(1-z)/(1-v),z/v,(w-z)/(u-v)
    return (a,c,a*c*b/e,a*c*d/e,b*d/e,b*d),a*c*b*d/e

def code(w):
    if w in ids: return ids[w]
    if w==1: return 0
    if w==-1: return 1
    a=len(vals)
    vals.append(w)
    ids[w]=a;ids[1/w]=-a
    return a
ids={};vals=[Q(1),Q(-1)]

def factor(*args):
    v=[x for x in args if x]
    r=[]
    for a in v:
        if -a in r: r.remove(-a)
        elif abs(a)==1 and (1 in r or -1 in r): r.remove(1 if 1 in r else -1)
        else: r.append(1 if abs(a)==1 else a)
    k=tuple(sorted(r)); z=tuple(sorted(-x if x!=1 else 1 for x in r))
    assert k!=z
    return (k,1) if k<z else (z,-1)

def affine(x,K):
    A,C,D,B,U,V=x
    f=A*C*U/K
    a,c,b,d,g=map(code,(A/f,C/f,K/(B*f),K/(D*f),V/U))
    ans=[]
    for H,J in [((a,c),(b,d)),((b,d),(0,g)),((0,g),(a,c))]:
        ans.extend(factor(i,-j) for i in H for j in J)
    ans.extend([factor(g,-b,-d),factor(a,c,-g),factor(b,d,-a,-c)])
    c=Counter()
    for a,n in ans: c[a]+=n
    return tuple(sorted((a,n) for a,n in c.items() if n))

def rational(w):
    return vals[abs(w)] if w>=0 else 1/vals[-w]

def main():
    orbits={};need=Counter()
    with open('paired-endpoints.csv') as f:
        for i,(piece,h,fam,coeff,u,v,w,z) in enumerate(list(csv.reader(f))[1:]):
            p,q=(Q(u),Q(v)),(Q(w),Q(z))
            key,sg=group_key(rows(p,q))
            x,K=config(p,q)
            if sg==-1: x,K=tuple(1/t for t in x),1/K
            # Independent of the chosen first entry, order and projective scale.
            signature=min((tuple(sorted(v/t for v in x)),K/t**2) for t in x)
            if key in orbits: assert signature==orbits[key][3]
            else: orbits[key]=(x,K,i,signature,sg)
            need[key]+=sg*int(coeff)
    assert len(orbits)==150 and all(need.values())
    perms=[p for p in permutations(range(6)) if p[0]<p[1] and p[2]<p[3]]
    # These two pair swaps just permute a,c and b,d in the unordered edge list.
    assert len(perms)==180
    cols=[];keys=[];src=[];counts=[];inv=defaultdict(list)
    for k,(key,(x,K,i,sig,sg)) in enumerate(orbits.items()):
        sub={}
        for p in perms:
            L=affine(tuple(x[j] for j in p),K)
            if L in sub: continue
            assert 0<len(L)<=15
            # Verify each new column at the endpoint without assuming a matching.
            ev=Counter()
            for a,n in L:
                w=Q(1)
                for c in a: w*=rational(c)
                put(ev,w,1/w,n)
            assert tuple(sorted((a,n) for a,n in ev.items() if n))==key
            sub[L]=p
            idx=len(cols)
            cols.append(L);keys.append(k);src.append((i,sg,''.join(str(a+1) for a in p)))
            for a,n in L: inv[a].append(idx)
        counts.append(len(sub))
    print("PASS  ordered endpoints grouped in",len(orbits),"projective orbits up to permutation and inversion")
    print("frames covered =",720*len(orbits),", distinct oriented full columns =",len(cols))
    print("number of columns per orbit =",sorted(Counter(counts).items()))
    print("row multiplicities =",sorted(Counter(map(len,inv.values())).items()))
    priv=[sum(len(inv[a])==1 for a,m in col) for col in cols]
    print("truly private rows per column =",sorted(Counter(priv).items()))
    per=[min(n for n,kk in zip(priv,keys) if kk==k) for k in range(len(orbits))]
    print("sum of least private-row counts over classes =",sum(per),", counts =",sorted(Counter(per).items()))
    first={}; live=set(range(len(cols)))
    while True:
        singles={v[0]:a for a,v in inv.items() if len(v)==1}
        if not singles:break
        for i,a in sorted(singles.items()):
            assert inv[a]==[i]
            first[i]=a;live.remove(i)
            for t,n in cols[i]: inv[t].remove(i)
    print("forced zero by singleton elimination =",len(first),"remaining =",len(live))
    bad=set(range(len(orbits)))-{keys[i] for i in live}
    print("contradicted nonzero class totals =",len(bad))
    assert not live and len(cols)==13500 and len(bad)==150
    if bad:
        k0=min(bad)
        print("first contradicted orbit =",k0,"required total =",list(need.values())[k0])
        print("PASS  affine signed mixtures fail even after the sextuple frame expansion")
    else:
        print("inconclusive after singleton elimination")
    if '--csv' in __import__('sys').argv:
        with open('frame-pivots.csv','w',newline='') as f:
            w=csv.writer(f); w.writerow(['column','class','source_row','orient','frame','row_factors','entry'])
            for i,a in first.items():
                w.writerow([i,keys[i],*src[i],' '.join(str(rational(x)) for x in a),dict(cols[i])[a]])
if __name__=='__main__':main()
