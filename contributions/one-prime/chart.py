"""One true six-point boundary versus a common distribution in all charts."""
from fractions import Fraction as F
from itertools import permutations,combinations
from math import gcd
if not __debug__:raise RuntimeError('Assertions required')
Y=[None,0,1,3,8,27]
def wedge(a,b):
    if a==b:return 0
    return (a-b) if None not in (a,b) else (1 if a is None else -1)
def pair(a,b,c,d,e):
    def f(t):
        return F(wedge(t,b)*wedge(c,a),wedge(t,a)*wedge(c,b))
    return f(d),f(e)
def primefactors(n):
    assert n
    n=abs(n);i=2
    while i*i<=n:
        if n%i==0:
            yield i
            while n%i==0:n//=i
        i+=1
    if n>1:yield n
# All failures of distinct coordinates or distinct normalized pairs mod p.
bad=set()
for a,b in combinations(Y,2):bad.update(primefactors(wedge(a,b)))
P=[pair(*t) for i in range(6) for t in permutations(Y[:i]+Y[i+1:])]
assert len(set(P))==720
for (a,b),(c,d) in combinations(P,2):
    bad.update(primefactors(gcd((a-c).numerator,(b-d).numerator)))
print('All 720 pairs distinct over Q. Exceptions mod p:',sorted(bad))
for p in (101,1009,10007,65537):
    def reduce(x):return x.numerator*pow(x.denominator,-1,p)%p
    pairs={(reduce(a),reduce(b))for a,b in P}
    assert (len(pairs)!=720)==(p in bad)
    def maps(x):
        if x is None:return (None,None,3*pow(2,-1,p)%p)
        return x*pow(3,-1,p)%p,(x-1)*pow(2,-1,p)%p,3*(x-1)*pow(2*x,-1,p)%p if x else None
    Q=[None];seen=set(Q)
    for x in Q:
        for y in maps(x):
            if y not in seen:seen.add(y);Q.append(y)
    assert len(Q)==p+1
    print(p,len(pairs),'pairs, same-chart support at least',len(Q),'on the prime line')
