"""Exact rational arithmetic for the block-copy projection and Adams projector.
This tests coefficient identities, not vanishing or existence of a filling.
"""
from fractions import Fraction as Q
from math import comb, factorial
from itertools import product, combinations
if not __debug__: raise RuntimeError("Run without -O")

def block(d):
    return [Q((-1)**(m-1)*comb(d,m),m) for m in range(1,d+1)]

def exterior(r):
    # Matrix row q-1 gives coefficients of wedge k for k=1..r.
    rows=[[Q(0)]*r for _ in range(r)]
    for k in range(1,r+1):
        p=[Q((-1)**(k-1),factorial(r-1))]
        for a in range(1,r):
            p=[(r-k-a)*b+c for b,c in zip(p+[0],[0]+p)]
        for j,c in enumerate(p): rows[j][k-1]=c
    return rows

def project(r,q):
    if q<1 or r<1: raise ValueError("r,q positive")
    return exterior(r)[q-1] if q<=r else [Q(0)]*r

def projcheck(top=32):
    checks=0
    for d in range(1,top+1):
        W=block(d)
        for j in range(1,d+1):
            assert sum(c*m**j for m,c in enumerate(W,1))==int(j==1)
        for i in range(1,d):
            for j in range(1,d-i+1):
                assert sum(c*comb(m,i)*comb(m,j) for m,c in enumerate(W,1))==0
        # Apply the vector identity (7.1) to each exterior coefficient.
        # The matrix below has rows Psi(c_j) in the c_k basis.
        r=d; A=exterior(r)
        psi=[[2*(-1)**(j+k)*comb(r,2*j-k) if 0<=2*j-k<=r else 0
              for k in range(1,r+1)] for j in range(1,r+1)]
        assert all(sum(row[k] for row in A)==int(k==0) for k in range(r))
        for q,row in enumerate(A,1):
            for k in range(r):
                assert sum(row[j]*psi[j][k] for j in range(r))==2**q*row[k]
                checks+=1
        if r>=2:
            assert all(row[r-k-1]==(-1)**q*row[k-1] for q,row in enumerate(A,1) for k in range(1,r))
            assert A[0][:-1]==[0]*(r-1) and A[0][-1]==1
            assert A[1][:-1]==[Q(1,(r-1)*comb(r-2,k-1)) for k in range(1,r)]
            assert A[-1]==[Q((-1)**k,factorial(r-1)) for k in range(r)]
    print("PASS  copy projection, binomial products and exterior projectors through",top)
    print("PASS  individual Adams eigen-coefficient equalities =",checks)
    print("rank 4, weight 2, determinant dropped:",[str(c) for c in project(4,2)[:-1]])
    print("block coefficients at degree 4:",[str(c) for c in block(4)])

def covercheck(n=3):
    # Boolean slots indexed by a nonempty face mask and a pentad coordinate.
    # In the zero / difference basis each face deletes the active masks
    # containing that face, so common-kernel dimension is the number of covers.
    # Independent dimension check by inclusion-exclusion in the original basis.
    for d in range(1,n+1):
        masks=[i for i in range(1,1<<d) for j in range(2)]
        count=0; width=0
        for bits in product([0,1],repeat=len(masks)):
            act=[i for i,b in zip(masks,bits) if b]
            def covers(ms):
                return all(any(a & (1<<j) for a in ms) for j in range(d))
            if not covers(act): continue
            count+=1
            for j in range(len(act)-1,-1,-1):
                if covers(act[:j]+act[j+1:]): act.pop(j)
            assert covers(act) and len(act)<=d
            width=max(width,len(act))
        assert count==sum((-1)**j*comb(d,j)*2**(2*(2**(d-j)-1)) for j in range(d+1))
        print("PASS  degree",d-1,"binary-slot cover count",count,"max retained directions",width)
if __name__=="__main__":
    projcheck()
    covercheck()
