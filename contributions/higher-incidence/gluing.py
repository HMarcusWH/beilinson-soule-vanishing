"""Projectivities for the isolated replay. Infinity is None."""
from fractions import Fraction as Q
from itertools import combinations
def sign(p): return (-1)**sum(a>b for a,b in combinations(p,2))
def omit(t,i): return t[:i]+t[i+1:]
def perm(t,h): return tuple(t[i] for i in h)
def det(a,b):
    if a is None:return Q(1)
    if b is None:return Q(-1)
    return a-b
def cr(t):
    a,b,c,d=t
    return (det(d,b)*det(c,a))/(det(d,a)*det(c,b))
unit=(Q(1),Q(0),Q(0),Q(1))
def mat(a,b,c,d):
    assert a*d!=b*c
    v=tuple(map(Q,(a,b,c,d)))
    t=next(x for x in v if x)
    return tuple(x/t for x in v)
def mul(g,h):
    a,b,c,d=g;e,f,l,m=h
    return mat(a*e+b*l,a*f+b*m,c*e+d*l,c*f+d*m)
def inv(g):
    a,b,c,d=g
    return mat(d,-b,-c,a)
def act(g,x):
    a,b,c,d=g
    u,v=(a,c) if x is None else (a*x+b,c*x+d)
    return u/v if v else None
def apply(g,F):return tuple(act(g,x) for x in F)
def hv(x):return (Q(1),Q(0)) if x is None else (Q(x),Q(1))
def frame(F):
    # map infinity, zero, one to F[:3]
    (a,c),(b,d),(u,v)=map(hv,F[:3])
    L=u*d-v*b;R=a*v-c*u
    return mat(L*a,R*b,L*c,R*d)
def transport(F,H):
    g=mul(frame(H),inv(frame(F)))
    assert apply(g,F)==H
    return g
