"""A finite lift for the signed two-permutation boundary. Pure Python 3.
Configurations are emitted as ordered paths of five projective points.
Each path is specified by its pair of ends, with the interpolation below.
"""
from fractions import Fraction as Q
from itertools import permutations, combinations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import factorial
import csv
if not __debug__: raise RuntimeError('Assertions must be enabled')
# The initial six-point frame is moved by x -> 1/(1+x).
X=(Q(0),Q(1),Q(1,2),Q(1,18),Q(1,60),Q(1,138))
Y=tuple(map(Q,(7,29,53,211,997)))
I=tuple(range(5)); S=tuple(permutations(I)); ID=I
V=((0,1,2,3),(1,0,3,2),(2,3,0,1),(3,2,1,0))
types=((1,1,1,1,1),(2,1,1,1),(2,2,1),(3,1,1),(3,2),(4,1),(5,))
beta=dict(zip(types,(17,9,1,5,-3,1,-3)))
fam={ '2': (0,1,2,4,3), '4': (0,2,3,4,1), '23': (1,2,0,4,3) }
weight={'2':3,'4':1,'23':-2}

def sign(p): return (-1)**sum(a>b for a,b in combinations(p,2))
def inv(p): return tuple(p.index(i) for i in I)
def conj(h,q): return tuple(h[q[h.index(i)]] for i in I)
def cyc(p):
    remain=set(I);type_=[]
    while remain:
        n=0;i=min(remain)
        while i in remain:
            remain.remove(i);i=p[i];n+=1
        type_.append(n)
    return tuple(sorted(type_,reverse=True))
bt={p:beta[cyc(p)] for p in S}
def subsets(xs,lo=0,hi=None):
    if hi is None: hi=len(xs)
    for k in range(lo,hi+1): yield from combinations(xs,k)
def omit(t,i): return t[:i]+t[i+1:]
def perm(t,h): return tuple(t[i] for i in h)
def det(a,b):
    if a is None:return Q(1)
    if b is None:return Q(-1)
    return a-b
def cr(t):
    a,b,c,d=t
    return (det(d,b)*det(c,a))/(det(d,a)*det(c,b))
def pair(t):return cr(t[:3]+t[3:4]),cr(t[:3]+t[4:])
def inframe(a,b,c,r):
    # Unique projectivity taking infinity,0,1 to finite a,b,c.
    den=r*(c-b)-(c-a)
    return (r*a*(c-b)-b*(c-a))/den if den else None

@lru_cache(None)
def prepare(x,p,J):
    # J is the set of difference slots. The graph of this projectivity
    # is fixed throughout the signed box independently of its corner.
    t=perm(x,p)
    bad=tuple(H for H in combinations(J,4) if cr(perm(x,H))==cr(perm(t,H)))
    H=(bad[0] if bad else J)[:3]
    b=tuple(x[i] if i in H else inframe(*perm(x,H),cr(perm(t,H)+t[i:i+1])) for i in I)
    assert len(set(b))==5 and pair(t)==pair(b)
    assert all(all(b[i]==x[i] for i in F) for F in bad)
    return b,bad

def path(a,b):
    # (numerator, denominator) pairs, coefficients ordered by increasing T-power.
    # For normalized pentads we also use the constant point at infinity.
    if a is None and b is None:return ((1,0),(0,0))
    assert a is not None
    if b is None:return ((a,1-a),(1,-1))
    return ((a,b-a),(1,0))

def corners(x,p,J):
    """Yield the averaged box with repetitions already combined.
    The unused auxiliary choices give the factorial numerator.
    The term format is coefficient, source tuple, normalized target tuple.
    """
    t,bad=prepare(x,p,J)
    for A in subsets(J):
        if any(set(H)<=set(A) for H in bad):continue
        m=Q((-1)**(len(J)-len(A))*factorial(len(A)),factorial(5))
        for ys in permutations(Y,5-len(A)):
            it=iter(ys)
            yield m,tuple(x[i] if i in A else next(it) for i in I),t

def high():
    # Gamma zero, endpoint image includes the deliberately added lower terms.
    for j in range(6):
        x=omit(X,j)
        for p in S:
            w=(-1)**j*4*bt[p]
            for J in subsets(I,3):
                for m,a,b in corners(x,p,J):
                    yield m*w,a,b

def low():
    # Coefficients in the endpoint expansion of high at |A|<=2.
    # Interpolate AFTER simultaneous reordering to target order.
    # Return the paths in the original order, so the endpoint is exact.
    # The affine paths commute with applying the same permutation to both ends.
    for j in range(6):
        x=omit(X,j)
        for A in subsets(I,0,2):
            c=(-6,3,-1)[len(A)]
            for p in S:
                m=Q((-1)**j*4*bt[p]*c*factorial(len(A)),120)
                for ys in permutations(Y,5-len(A)):
                    it=iter(ys)
                    a=tuple(x[i] if i in A else next(it) for i in I)
                    yield m,a,perm(x,p)

def odd_reordering_lift():
    # First sum is the original ordered odd words, the second is minus
    # their canonical ordering. Use the same paths in the two orders.
    for j in range(6):
        x=omit(X,j)
        for h in S:
            for k in fam:
                p=conj(h,fam[k])
                y=perm(x,p);m=(-1)**j*weight[k]
                yield m*sign(h),perm(x,h),perm(y,h)
                yield -m,x,y

def even():
    # Identity and two transpositions are bad, hence omitted.
    # Paired inverse words cancel by time reversal after a simultaneous reorder.
    for j in range(6):
        x=omit(X,j)
        for p in S:
            if cyc(p) in [(3,1,1),(5,)]:
                yield 4*(-1)**j*bt[p],x,perm(x,p)

def transposition():
    # Use normalized 0 and 1 ends of the pentad, with constant infinity.
    for j in range(6):
        x=omit(X,j)
        for h in S:
            u,v=pair(perm(x,h))
            yield 3*(-1)**j*sign(h),(None,Q(0),Q(1),u,v),(None,Q(0),Q(1),v,u)

def pentad_part():
    """Stream the complete lift. Each summand is a signed ordered pentad.
    For a=b=None keep infinity constant. Convert by Six-tuples Prop. 2.1.
    This is large. verify.py proves the cancellations in grouped form.
    """
    yield from high()
    for f in (low,even,transposition):
        for m,a,b in f(): yield -m,a,b
    yield from odd_reordering_lift()

def archive():
    with open('paired-endpoints.csv') as f:
        D=list(csv.DictReader(f))
    assert len(D)==1440
    for i,r in enumerate(D):
        j=int(r['deleted']);h=tuple(map(int,r['word']));k=r['family']
        x=perm(omit(X,j),h);y=perm(x,fam[k])
        assert (j,h,k)==(i//240,S[(i%240)//2],('4','23')[i%2])
        assert pair(x)+pair(y)==tuple(Q(r[n]) for n in ('u0','v0','u1','v1'))
        assert int(r['coefficient'])==(-1)**j*sign(h)*weight[k]
    print('PASS  all 1440 ordered endpoint pairs and signs agree with the archived CSV')

def witness():
    """Full Gamma-zero lift with exactly the original ordered endpoints.
    A pentad record uses the five paths from a to b (constant infinity allowed).
    A triangle record gives the words p,q for u=(1-p)/(1-p*q), v=q*u.
    Use the final split recipe in the note to obtain the separate nine and six.
    """
    from triangles import repairs
    for m,a,b in pentad_part():yield 'pentad',m,a,b
    for m,p,q in repairs():yield 'triangle',m,p,q
