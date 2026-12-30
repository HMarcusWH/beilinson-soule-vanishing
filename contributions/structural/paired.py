"""Reconstruct the archived two permutations on a six-point boundary.
Only endpoint cancellation is asserted. The entry pair of a row determines
its naive affine lifts via replay.line. No current screenshot data are assumed.
"""
from fractions import Fraction as Q
from itertools import permutations,combinations
from math import prod
from collections import Counter
import csv,sys
if not __debug__: raise RuntimeError("Run without -O")

def det(a,b):
    if a is None: return Q(1)
    if b is None: return Q(-1)
    return a-b

def normalize(p):
    a,b,c,x,y=p
    return tuple(det(z,b)*det(c,a)/(det(z,a)*det(c,b)) for z in (x,y))

def sign(h):
    return (-1)**sum(x>y for x,y in combinations(h,2))

def labels(p,q):
    u,v=p; w,z=q
    a,b,c,d,e=w/u,(1-w)/(1-u),(1-z)/(1-v),z/v,(w-z)/(u-v)
    x=(a,c,a*c*b/e,a*c*d/e,b*d/e,b*d)
    K=a*c*b*d/e
    assert prod(x)==K**3 and sum(x)==K*sum(1/y for y in x)
    res=[i*j/K for i,j in combinations(x,2)]
    assert len(res)==15 and all(t not in [0,1,-1] for t in res)
    return res

def example():
    X=[None,Q(0),Q(1),Q(17),Q(59),Q(137)]
    # Image conventions from Paired-configurations, section 1.
    families=[("4",(0,2,3,4,1),1),("23",(1,2,0,4,3),-2)]
    totals=[Counter(),Counter()]
    rows=[]
    for j in range(6):
        V=X[:j]+X[j+1:]
        piece=Counter()
        for h in permutations(range(5)):
            P=[V[i] for i in h]
            p=normalize(P)
            for k,(fam,pi,m) in enumerate(families):
                q=normalize([P[i] for i in pi])
                t=(-1)**j*sign(h)*m
                rows.append([j,''.join(map(str,h)),fam,t,*p,*q])
                for a in labels(p,q):
                    w=min(a,1/a); c=t if w==a else -t
                    totals[k][w]+=c
                    piece[w]+=c
        print("deletion",j,"nonzero signed endpoint rows in combined pentad =",sum(v!=0 for v in piece.values()))
    s=totals[0].copy();s.update(totals[1])
    print("nonzero endpoint rows separately =",[sum(v!=0 for v in t.values()) for t in totals])
    assert not any(s.values())
    print("PASS  two permutations,",len(rows),"ordered terms,",15*len(rows),"occurrences, combined endpoint Gamma = 0")
    return rows

if __name__=="__main__":
    rows=example()
    if "--csv" in sys.argv:
        with open("paired-endpoints.csv","w",newline="") as f:
            w=csv.writer(f);w.writerow(["deleted","word","family","coefficient","u0","v0","u1","v1"])
            w.writerows(rows)
