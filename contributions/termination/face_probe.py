"""One exact specialization of the surviving four-face function.
A nonzero value rules out an identity of rational functions for this choice
of decoration. Equality at a point alone would not prove such an identity.
"""
from termination import *
from math import perm as nPr
import sys
# Use exact rational arithmetic specialized on a pair of conjugate arguments.
# After moving into the frame fixed by three original active points, use linear
# interpolation on each ordered vertex. This version assumes finite image.
def val(cr0,cr1,t):
    return cr0+t*(cr1-cr0)
def delta(p0,p1):
    assert p0 not in (0,1) and p1 not in (0,1)
    # The specialization of an odd symbol at 1 is zero.
    if p0==p1:return ()
    x=p0/p1;y=(1-p0)/(1-p1)
    return (y,1/x,x/y)

def coeff(z):
    if z==0: raise ValueError('bad specialization')
    if abs(z)==1:return None,0
    return (z,1) if z<1/z else (1/z,-1)

def form(F,Y,t=Q(11)):
    assert len(set(F+Y))==9
    # In a fixed face the six projective reorderings have equal weight 20.
    D=Counter()
    for P in list(permutations(range(4))):
        if P!=min(perm(P,v) for v in V): continue
        x=perm(F,P)
        for J in subsets(range(4),3):
            # For a matching fourth point the first three anchors also fit.
            H=J[:3]
            b=tuple(F[i] if i in H else inframe(*perm(F,H),cr(perm(x,H)+(x[i],))) for i in range(4))
            assert None not in b
            for A in subsets(J):
                if len(A)==4 and b==F:continue
                c=(-1)**(len(J)-len(A))*Q(120,nPr(5,4-len(A)))
                for a in permutations(Y,4-len(A)):
                    it=iter(a)
                    u=tuple(F[i] if i in A else next(it) for i in range(4))
                    assert cr(u)!=cr(b)
                    l=cr(tuple(val(y,z,t) for y,z in zip(u,b)))
                    r=cr(tuple(val(y,z,1-t) for y,z in zip(u,b)))
                    for w in delta(l,r):
                        h,s=coeff(w)
                        if s:D[h]+=s*c
    return Counter({w:n for w,n in D.items() if n})

def main():
    F=tuple(sorted(X[:4]))
    old=form(F,Y)
    h=lambda x:2*x+3
    F1=tuple(map(h,F));Y1=tuple(map(h,Y))
    moved=form(F1,Y);fixed=form(F1,Y1)
    assert old==fixed
    moved.subtract(old)
    diff={w:n for w,n in moved.items() if n}
    print('PASS  same cross ratio, identical transported decoration, difference = 0')
    print('residual rows after changing only the face representative =',len(diff))
    assert len(diff)==39780
    if diff:print('one nonzero specialized row and coefficient (common scale 120/20):',*next(iter(sorted(diff.items()))))
if __name__=='__main__':main()
