"""Small independent verifier for the exact projective filling.
No solver modules or generated graph information are imported.
"""
from files import read
from itertools import combinations,permutations
from fractions import Fraction as Q
from collections import Counter
import json
if not __debug__:raise RuntimeError('Assertions are required')
def ratios(F):
    assert len(set(F))==len(F) and None not in F
    return {(d-b)*(c-a)/((d-a)*(c-b)) for a,b,c,d in permutations(F,4)}
def add(D,t,n):
    assert len(set(t))==len(t)
    keys=sorted(t)
    D[tuple(keys)]+=n*(-1)**sum(a>b for a,b in combinations(t,2))
def checked(C,L,data):
    D=Counter()
    for t,n in C.items():add(D,t,n)
    for t,n in L.items():
        for i in range(len(t)):add(D,t[:i]+t[i+1:],-n*(-1)**i)
    assert len(data['generators'])==len(data['transport'])
    for M,rows in zip(data['generators'],data['transport']):
        a,b,c,d=map(Q,M);assert a*d-b*c
        for n,*t in rows:
            t=tuple(map(Q,t))
            y=tuple((a*x+b)/(c*x+d) for x in t)
            add(D,t,Q(n));add(D,y,-Q(n))
    if any(D.values()):raise ValueError('nonzero actual boundary')
def auxiliary(L,Y):
    counts=0
    for t in L:
        R=ratios(t)
        assert len(t)==6 and len(R)==90 and len(set(t+Y))==11
        for a,b,c,d in combinations(t+Y,4):
            if d in Y:
                assert (d-b)*(c-a)/((d-a)*(c-b)) not in R
                counts+=1
    return counts
def main():
    C=read('pentads.csv');L=read('filling.csv')
    data=json.load(open('moves.json'))
    assert len(C)==192 and len(L)==424
    checked(C,L,data)
    print('PASS  192 pentads equal the boundary of 424 six-tuples modulo 124 explicit transports')
    assert all(len(t)==5 and len(ratios(t))==30 for t in C)
    Y=tuple(map(Q,(10007,20011,30013,40009,50021)))
    print('PASS  all pentads and six-tuples generic,',auxiliary(L,Y),'mixed or auxiliary four-sets verified')
    t=next(iter(L));L[t]*=-1
    try:checked(C,L,data)
    except ValueError as ex:assert str(ex)=='nonzero actual boundary'
    else:raise AssertionError('missing negative control')
    print('PASS  wrong sign on a single six-tuple rejected')
if __name__=='__main__':main()
