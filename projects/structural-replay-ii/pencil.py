"""An exact nine-point pencil and the derivative obstruction.

Python 3.10+, standard library only.  Coefficient lists are in ascending
degree.  The geometric argument for the induced birational maps is in
the accompanying note.  No finite list of powers is used.
"""
from fractions import Fraction as Q
from itertools import permutations
from math import prod
if not __debug__:
    raise RuntimeError("Enable assertions")

def trim(a):
    s=list(a)
    while s and not s[-1]:s.pop()
    return s
def add(*args):
    out=[0]*max(map(len,args))
    for f in args:
        for i,x in enumerate(f):out[i]+=x
    return trim(out)
def scale(c,f):
    return trim(c*x for x in f)
def mul(*args):
    h=[1]
    for f in args:
        r=[0]*(len(h)+len(f))
        for i,x in enumerate(h):
            for j,y in enumerate(f):r[i+j]+=x*y
        h=trim(r)
    return h
def ev(f,t):
    return sum(x*t**i for i,x in enumerate(f))
def mod(f,p):
    return trim(x%p for x in f)
def rem(f,g,p):
    f=mod(f,p);g=mod(g,p)
    assert g
    c=pow(g[-1],-1,p)
    while len(f)>=len(g):
        f=mod(add(f,scale(-c*f[-1],[0]*(len(f)-len(g))+g)),p)
    return f
def gcd(a,b,p):
    while b:a,b=b,rem(a,b,p)
    return mod(scale(pow(a[-1],-1,p),a),p)
def power(a,b,g,p):
    z=[1]
    while b:
        if b&1:z=rem(mul(z,a),g,p)
        a=rem(mul(a,a),g,p);b//=2
    return z
def irreducible(g,p):
    # If reducible it has an irreducible factor of degree <= deg(g)/2.
    t=[0,1];z=t
    for i in range(1,len(g)):
        z=power(z,p,g,p)
        if i<=(len(g)-1)//2:
            if gcd(g,add(z,scale(-1,t)),p)!=[1]:return False
    return z==t
def determinant(M):
    n=len(M)
    return sum((-1)**sum(s[i]>s[j] for i in range(n) for j in range(i+1,n))
        *prod(M[i][j] for i,j in enumerate(s)) for s in permutations(range(n)))
def nodal():
    X=[0,-3,-8,3]; Y=[24,1,0,-1]; Z=[0,1,0,-1]
    M=[[-8,3,-8],[0,-1,24],[0,-1,0]]
    assert determinant(M)==-192
    st=[[-1,0,1],[0,-1,0,1],[1]]
    assert [add(*(scale(c,f) for c,f in zip(r,st))) for r in M]==[X,Y,Z]
    N=add(mul(st[1],st[1]),scale(-1,mul(st[0],st[0],add(st[0],[1]))))
    assert not N
    P=lambda t:tuple(ev(f,t) for f in [X,Y,Z])
    assert P(0)==(0,24,0) and P(3)==(0,0,-24)
    assert P(1)==P(-1)==(-8,24,0)
    F=add(mul(Y,Y,Z),scale(-1,mul(X,X,X)),mul(X,Z,Z))
    R=[-192,-80,157,15,-162,-102,133,-25]
    assert F==mul([0,-3,1],R) and len(F)==10 and ev(F,1)==ev(F,-1)==512
    assert ev(R,0)*ev(R,3)!=0
    assert irreducible(R,23) and len(mod(R,23))==8
    a=[5,-9,1]; b=[2,-12,-4,9,6,1]
    assert mod(R,29)==mod(scale(4,mul(a,b)),29)
    assert irreducible(a,29) and irreducible(b,29)
    assert not irreducible(R,29)
    # A 7-cycle and any transposition yield a connected graph of swapped pairs.
    for i in range(1,7):
        assert len({i*j%7 for j in range(7)})==7
    # In a line equation evaluated at t, the values at 1 and -1 agree.
    assert all(ev(f,1)==ev(f,-1) for f in [X,Y,Z])
    u=lambda t:Q(t-1,t+1)
    assert u(0)==-1 and u(3)==Q(1,2)
    lam=(u(3)/u(0))**2
    assert lam==Q(1,4) and lam<1
    print("determinant",determinant(M),"septic",R,"irreducible mod 23, factor degrees 2+5 mod 29")
    print("nodal branch multipliers",lam,1/lam,"off E at",P(1))

def switch():
    basis=[tuple(int(i==j) for j in range(10)) for i in range(10)]
    def dot(u,v):
        return u[0]*v[0]-sum(x*y for x,y in zip(u[1:],v[1:]))
    def l(*terms):
        return tuple(sum(a*v[i] for a,v in terms) for i in range(10))
    def diff(a,*vs):
        return l((1,a),*((-1,v) for v in vs))
    original,*pts=basis
    fibre=diff(l((3,original)),*pts)
    maps=[]
    for j in range(2):
        H=original;P=pts[j];R=diff(H,P)
        E=[v for v in pts if v!=P]
        for i in range(0,8,2):
            A,B=E[i:i+2]
            H,P,E[i],E[i+1]=(diff(l((2,H)),P,A,B),diff(H,A,B),diff(R,B),diff(R,A))
            assert diff(H,P)==R and diff(l((3,H)),P,*E)==fibre
            for u in [P,*E]:
                assert dot(H,u)==0 and dot(u,u)==-1
            assert dot(H,H)==1
        images=[P if k==j else diff(R,v) for k,v in enumerate(pts)]
        assert set(E)==set(images)-{P}
        M=[H,*images]
        for r,v in enumerate(M):
            for s,w in enumerate(M):assert dot(v,w)==dot(basis[r],basis[s])
            assert l(*zip(v,M))==basis[r]
        assert H==diff(l((5,original)),l((4,pts[j])),*(v for k,v in enumerate(pts) if k!=j))
        maps.append(M)
    act=lambda M,v:l(*zip(v,M))
    g=lambda v:act(maps[1],act(maps[0],v))
    assert g(g(fibre))==fibre and g(g(original))[0]>1
    print("both degree-five involutions, four proper pivot changes each, composite square degree",g(g(original))[0])

if __name__=="__main__":
    nodal();switch()
