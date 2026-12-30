"""Exact full-label residual of the archived permutation test with affine lifts.
For c in QQ*, epsilon(1-T+cT) has a free zero/pole pair indexed by c,1/c,
except c=1 (identity) and c=-1 (constant -1). Track those factors exactly.
"""
from fractions import Fraction as Q
import csv
from collections import Counter
from itertools import combinations
from math import prod
from paired import labels
if not __debug__: raise RuntimeError("Run without -O")

def normal(factors):
    parity=0; ex=Counter()
    for c,n in factors:
        if c==1: continue
        if c==-1: parity+=n; continue
        assert c
        a=min(c,1/c)
        ex[a]+=n if c==a else -n
    return (parity%2,tuple(sorted((c,n) for c,n in ex.items() if n)))

def inverse(w): return (w[0],tuple((c,-n) for c,n in w[1]))
def endpoint(w): return (-1)**w[0]*prod(c**n for c,n in w[1])

def rows(p,q):
    u,v=p; w,z=q
    a,b,c,d,e=w/u,(1-w)/(1-u),(1-z)/(1-v),z/v,(w-z)/(u-v)
    # x1,x2,x3,x4,x5,x6 and K as factor exponents
    xs=[[(a,1)],[(c,1)],[(a,1),(c,1),(b,1),(e,-1)],
        [(a,1),(c,1),(d,1),(e,-1)],[(b,1),(d,1),(e,-1)],[(b,1),(d,1)]]
    Ki=[(a,-1),(b,-1),(c,-1),(d,-1),(e,1)]
    res=[normal(i+j+Ki) for i,j in combinations(xs,2)]
    assert [endpoint(t) for t in res]==labels(p,q)
    return res

def put(D,t,i,m):
    if i==t: return
    D[min(i,t)] += m if t<i else -m

def main():
    residual=Counter(); bypiece={}; fams={}
    with open('paired-endpoints.csv') as f:
        for J,h,fam,coeff,u,v,w,z in list(csv.reader(f))[1:]:
            p=Q(u),Q(v);q=Q(w),Q(z)
            for t in rows(p,q):
                for D in (residual,bypiece.setdefault(J,Counter()),fams.setdefault(fam,Counter())):
                    put(D,t,inverse(t),int(coeff))
    count=lambda c:sum(v!=0 for v in c.values())
    print('nonzero rational-function rows per deletion =',[count(c) for c in bypiece.values()])
    print('nonzero rational-function rows per family =',[count(c) for c in fams.values()])
    image=Counter()
    for t,m in residual.items():
        w=endpoint(t); put(image,w,1/w,m)
    print('all deletions combined, nonzero rational-function rows =',count(residual))
    print('nonzero signed endpoint rows after specialization =',count(image))
    assert not count(image)
    print('PASS  all 21600 factorized rational labels checked against independent endpoint formulas')
    import sys
    if '--csv' in sys.argv:
        with open('paired-residual.csv','w',newline='') as f:
            writer=csv.writer(f);writer.writerow(['coefficient','endpoint','minus_sign_bit','epsilon_factors_c_and_exponent'])
            for t,m in sorted(residual.items()):
                if m: writer.writerow([m,endpoint(t),t[0],' '.join(f'{c}^{n}' for c,n in t[1])])

if __name__=='__main__': main()
