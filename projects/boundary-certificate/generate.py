"""Exact paired boundary calculations on affine and nonlinear lifts.
All vertices are projective. None denotes infinity. Use without -O.
"""
from functools import lru_cache as memoize, reduce
from itertools import permutations, combinations, product
from math import prod
from collections import Counter, defaultdict
from fractions import Fraction as Q
import sys,os,json,csv
from pathlib import Path
assert __debug__
cache=memoize(None)
X=(None,*map(Q,[0,1,17,59,137]))
Y=tuple(range(6))
def det(a,b):
    if a is None:return Q(1)
    if b is None:return Q(-1)
    return a-b
def normalize(p):
    a,b,c,*q=p
    return tuple(det(z,b)*det(c,a)/(det(z,a)*det(c,b)) for z in q)
def sign(p):
    return (-1)**sum(x>y for x,y in combinations(p,2))
def clean(c):return Counter({k:v for k,v in c.items() if v})
def omit(s,i):return s[:i]+s[i+1:]
def permtype(p):
    seen=set(); a=[]
    for i in range(len(p)):
        n=0
        while i not in seen:
            n+=1;seen.add(i);i=p[i]
        if n:a.append(n)
    return tuple(sorted(a,reverse=True))
@cache
def frame(B):return normalize(tuple(X[y] for y in B))
@cache
def ratio(a,b,t):return det(X[t],X[a])/det(X[t],X[b])
def W():
    out=Counter()
    for j in Y:
        I=omit(Y,j)
        for p in permutations(range(5)):
            deg=permtype(p)
            h={(2,1,1,1):9,(4,1):1,(3,2):-3}.get(deg,0)
            if h:out[I,tuple(I[i] for i in p)]+=(-1)**j*h
    assert len(out)==360
    return out
def rawboundary(C):
    D=Counter()
    for (I,B),n in C.items():
        for i in range(len(I)):D[omit(I,i),frame(omit(B,i))]+=(-1)**i*n
    return clean(D)
def same():
    return Counter({(omit(Y,j),omit(Y,j)):60*(-1)**j for j in Y})

@cache
def reorder(B,A):
    slots=tuple(i for i in range(len(B)) if i not in A)
    return tuple(B[i] for i in A+slots),sign(A+slots)
@cache
def triples(a,b,c):
    return ((Q(1),b/a,c/a),(Q(1),c/b,a/b),(Q(1),a/c,b/c))
@cache
def tcanon(a,b,c):
    if len({a,b,c})<3:return 0,(Q(0),Q(0))
    p=min(triples(a,b,c));q=min(triples(a,c,b))
    assert p!=q
    return (1,p[1:]) if p<q else (-1,q[1:])
def flip(u):
    return tcanon(Q(1),1/u[0],1/u[1])
@cache
def pairkey(B):
    a,b,*t=B
    return tcanon(*(ratio(a,b,z) for z in t))
def get2(C):
    out=defaultdict(Counter)
    for (I,B),n in C.items():
        for ij in combinations(range(len(I)),2):
            R,s=reorder(B,ij)
            w,u=pairkey(R)
            out[tuple(I[i] for i in ij)][u]+=s*w*n
    return {p:clean(z) for p,z in out.items() if any(z.values())}
def d2(c):
    out=Counter()
    for (x,y),n in c.items():
        for a in (x,y/x,1/y):
            if a*a!=1:out[min(a,1/a)]+=n if a<1/a else -n
    return clean(out)
def split(z):
    p=z.copy(); m=z.copy()
    for t,n in z.items():
        s,r=flip(t)
        p[r]+=n*s;m[r]-=n*s
    return clean(p),clean(m)
def checklow(C):
    a=Counter();b=defaultdict(Counter)
    for (I,B),n in C.items():
        a[tuple(sorted(B))]+=sign(B)*n
        for i in range(5):
            R,s=reorder(B,(i,))
            b[I[i]][R[0],tuple(sorted(R[1:]))]+=s*sign(R[1:])*n
    assert not any(a.values()) and not any(clean(z) for z in b.values())
def rowcheck(c,parity=-1):
    m=defaultdict(Counter)
    for (i,j),z in c.items():
        m[i].update(z)
        if parity==1:m[j].update(z)
        else:m[j].subtract(z)
    assert not any(clean(y) for y in m.values())

def add(z,k,n):
    if n:z[k]+=n
def times(z,n):
    return Counter({k:v*n for k,v in z.items() if v*n})
def acc(z,y,v):
    if v:
        for i,k in y.items():z[i]+=k*v
def tet(z,a,b,c,n=1):
    p=tuple(map(Q,(1,a,a*b,a*b*c)))
    if len(set(p))!=4 or n==0:return
    q=sorted(p)
    candidates=[]
    for f in q:
        u=tuple(t/f for t in p)
        candidates.append((tuple(sorted(u)),sign(u)))
    k,v=min(candidates)
    assert all(w==v for r,w in candidates if r==k)
    z[k]+=n*v
def assoc(z,x,y,t,n=1):
    tet(z,t,y,x,n);tet(z,x,y,t,-n)
@cache
def face3(p):
    z=Counter()
    for i in range(4):
        s,t=tcanon(*omit(p,i))
        z[t]+=(-1)**i*s
    return clean(z)
def dihedrals():
    L={}
    for i,j in combinations(range(6),2):
        if j==i+1 or i==0 and j==5:continue
        L[i,j]=ratio((j+1)%6,j,i)/ratio((j+1)%6,j,(i+1)%6)
    assert len(set(L.values()))==9
    D={}
    def put(w):
        a=prod(w,start=Q(1))
        assert a not in D or sorted(w)==sorted(D[a])
        D[a]=tuple(w)
    def rect(i,j,k,l):
        return [L[tuple(sorted([a%6,b%6]))] for a in range(i,j) for b in range(k,l)]
    for i,j,k,l in combinations(range(6),4):
        h=rect(i,j,k,l);g=rect(j,k,l,i+6)
        assert prod(h)+prod(g)==1
        for w in [h,g,[-Q(1)]+h+[1/t for t in g]]:
            put(w);put([1/a for a in reversed(w)])
    assert len(D)==90
    return L,D
DIO,WORDS=dihedrals()
def word(u):return WORDS[u] if u!=1 else ()
def sort_into(z,u,n):
    w=list(u);key=lambda x:(max(x,1/x),x)
    i=0
    while i<len(w)-1:
        if w[i]*w[i+1]==1:
            del w[i:i+2]
            i=max(i-1,0);continue
        if key(w[i])>key(w[i+1]):
            p=prod(w[:i],start=Q(1));b,c=w[i:i+2]
            assoc(z,p,b,c,n);assoc(z,p,c,b,-n)
            w[i:i+2]=c,b
            i=max(i-1,0)
        else:i+=1
    return w
def S(u,x,y,n=1):
    for a,b in [(x,y),(y,x)]:
        s,k=tcanon(Q(1),a,a*b)
        if s:u[k]+=s*n
def cost(c,w,n=1):
    p=Q(1)
    for t in w:S(c,p,t,n);p*=t

@cache
def bound_sym(x,y):
    # S(x,y) = C(w(xy)) - C(w(x)) - C(w(y)) + d out.
    out=Counter()
    a,b,c=word(x),word(y),word(x*y)
    p=Q(1)
    for t in b:
        assoc(out,x,p,t,-1); p*=t
    assert sort_into(out,a+b,1)==sort_into(out,c,-1)
    v=Counter()
    S(v,x,y)
    cost(v,c,-1);cost(v,a);cost(v,b)
    for trip,n in clean(out).items():acc(v,face3(trip),-n)
    assert not clean(v)
    return clean(out)
def minus_fill(t):
    assert not d2(t) and not split(t)[0]
    z=Counter()
    for (a,b),m in t.items():
        w,k=flip((a,b))
        if k<(a,b):continue
        if k==(a,b):assert w==-1
        n=Q(m,2) if k==(a,b) else Q(m)
        acc(z,bound_sym(a,b/a),n)
        for r,g in ((a,-1),(b/a,-1),(b,1)):
            acc(z,bound_sym(r,1/r),n*g/2)
    u=Counter()
    for k,m in clean(z).items():acc(u,face3(k),m)
    assert clean(u)==t
    return clean(z)

from math import perm,comb
BR=(None,Q(0),Q(1))
BASE=(Q(0),None,Q(1))
stars=tuple(Q(1700004101+i,d) for i,d in zip([0,31,86,134,176],[7,13,31,11,101]))
def act(i,j,x):
    if x==X[i]:return None
    if x is None:return X[i]
    return X[i]+(X[j]-X[i])**2/(x-X[i])
def pool(i,j,r):
    return tuple(act(i,j,x) if t<r else x for t,x in enumerate(stars))
def pairs(a):return tuple(combinations(a,2))
@cache
def cr(t):
    x=normalize(t)[0]
    return min(x,1/x,1-x,1/(1-x),1-1/x,x/(x-1))

def high(C):
    H=Counter()
    for (I,B),n in C.items():
        for J in combinations(range(5),3):
            active=tuple(I[t] for t in J)
            extra=tuple(t for t in range(5) if t not in J)
            free=tuple(I[t] if t>J[-1] else -1 for t in extra)
            row=active+free
            R,s=reorder(B,J)
            H[row,frame(R)]+=s*n
    return clean(H)
def high_boundary(H):
    c=Counter()
    for (row,uv),n in H.items():
        c[row[:4],uv[0]]+=n
        c[row[:3]+row[4:],uv[1]]-=n
    return clean(c)
def low():
    C=Counter()
    for (I,B),n in same().items():
        for k in range(3):
            for J in combinations(range(5),k):
                # active labels are centered, every other label is a dummy
                R,s=reorder(B,J)
                C[tuple(I[i] for i in J),R]-=n*s
    c=Counter()
    for (I,R),n in C.items():
        for i in range(len(I),5):c[I,omit(R,i)]+=n*(-1)**i
    assert not clean(c)
    return C
def anchored(z):
    w=Counter()
    for (x,y),n in z.items():
        t=(Q(1),x,y)
        for i in range(3):
            a,b=(r/t[i] for r in omit(t,i))
            if a<b:w[a,b]+=(-1)**i*n
            else:w[b,a]-=(-1)**i*n
    v=Counter()
    for (a,b),n in w.items():v[b]+=n;v[a]-=n
    assert not clean(v)
    return clean(w)
def verify_tri(P):
    S=Counter()
    for (a,b),z in P.items():
        if a==0:continue
        assert not split(z)[1] and not d2(z)
        for i,j in [(0,a),(a,b),(b,0)]:
            for t,n in z.items():
                if i<j:S[(i,j),t]+=n
                else:
                    s,u=flip(t);S[(j,i),u]-=n*s
    assert clean(S)==Counter({(ij,t):n for ij,z in P.items() for t,n in z.items()})
    return {ij:anchored(z) for ij,z in P.items() if ij[0]}
def rawtriple(F,M):
    A={}
    rowcheck(F,1)
    for ij,z in F.items():
        a=Counter()
        for p,n in z.items():
            for i in range(4):a[omit(p,i)]+=(-1)**i*n
        A[ij]=a=clean(a)
        proj=Counter();e=Counter()
        for t,n in a.items():
            s,u=tcanon(*t)
            proj[u]+=s*n
            for i in range(3):e[omit(t,i)]+=(-1)**i*n
        assert not clean(e) and clean(proj)==M[ij]
    rowcheck(A,1)
    return A
def safe(H,U,A):
    rows=set()
    for (I,uv),n in H.items():
        rows.add(BR+uv)
        for J in combinations(range(5),4):
            if all(I[t]!=-1 for t in J):
                assert normalize(tuple(X[I[t]] for t in J))!=normalize(tuple((BR+uv)[t] for t in J))
    for z in U.values():
        for xy in z:rows.add(BASE+xy)
    for z in A.values():
        for t in z:rows.add((Q(0),None)+t)
    rows.update(tuple(X[i] for i in omit(Y,j)) for j in Y)
    avoid=set()
    for r in rows:
        assert len(set(r))==5
        for J in combinations(r,4):avoid.add(cr(J))
    assert len(set(X+stars))==11
    n=0
    for q in combinations(X+stars,4):
        if set(q)<=set(X):continue
        assert cr(q) not in avoid,(q,cr(q))
        n+=1
    for i,j in pairs(Y[1:]):
        anchors=(X[0],X[i],X[j])
        assert tuple(act(i,j,x) for x in anchors)==(X[i],X[0],X[j])
        for r in range(6):
            L=anchors+pool(i,j,r)
            assert len(set(L))==len(L)
            for q in combinations(L,4):
                assert cr(q) not in avoid,(q,cr(q),i,j)
                n+=1
        assert tuple(act(i,j,x) for x in pool(i,j,5))==stars
    return dict(seconds=len(rows),orbits=len(avoid),checks=n)
def costs(H,O,U,A):
    k1=sum(sum(comb(3,l)*perm(5,I.count(-1)+l) for l in range(4)) for I,_ in H)
    k2=sum(sum(comb(len(I),l)*perm(5,5-l) for l in range(len(I)+1)) for I,_ in O)
    k3=sum(map(len,U.values()))*6*5*2*perm(4,2)
    k4=sum(map(len,A.values()))*2*perm(5,3)
    return dict(high=k1,low=k2,plus=k3,minus=k4,total=k1+k2+k3+k4)

SCALE=240
points=list(X+stars)
for i,j in pairs(Y[1:]):
    for t in pool(i,j,5):
        if t not in points:points.append(t)
assert len(points)<256 and len(points)==len(set(points))
IDS={x:i for i,x in enumerate(points)}
allS=tuple(range(6,11))
@cache
def expand(I,k):
    # First k slots are centered. A -1 is an ordinary sampled slot.
    rows=[]
    for mask in product([False,True],repeat=k):
        tmp=tuple(-1 if i<k and mask[i] else t for i,t in enumerate(I))
        m=tmp.count(-1);w=4*SCALE*(-1)**sum(mask)//perm(5,m)
        assert abs(w)*perm(5,m)==4*SCALE
        for p in permutations(allS,m):
            it=iter(p)
            a=tuple(next(it) if v<0 else v for v in tmp)
            rows.append((a,w))
    return rows
@cache
def plus_rows(i,j):
    rows=[]
    for r in range(5):
        y=tuple(IDS[t] for t in pool(i,j,r))
        x=tuple(IDS[t] for t in pool(i,j,r+1))
        assert omit(y,r)==omit(x,r)
        for a,b in [(0,i),(i,j),(j,0)]:
            for l,k,s in [(a,b,1),(b,a,-1)]:
                for t,v in [(y[r],1),(x[r],-1)]:
                    for m,n in permutations(omit(y,r),2):
                        rows.append(((l,k,t,m,n),s*v*(SCALE//120)))
    return rows
@cache
def minus_rows(i,j):
    return [((a,b)+p,SCALE//60) for a,b in [(i,j),(j,i)] for p in permutations(allS,3)]
def blocks(H,O,U,A):
    # Each row has coefficient n*w/SCALE.
    for (I,r),n in sorted(H.items()):
        yield 'high',BR+r,n,expand(I,3)
    for (I,r),n in sorted(O.items()):
        yield 'low',tuple(X[t] for t in r),n,expand(I+(-1,)*(5-len(I)),len(I))
    for (i,j),z in sorted(U.items()):
        for t,n in sorted(z.items()):
            yield 'plus',BASE+t,n,plus_rows(i,j)
    for t in sorted({k for z in A.values() for k in z}):
        rows=[]
        for (i,j),z in sorted(A.items()):
            n=z[t]
            if n:
                for a,w in minus_rows(i,j):
                    u=w*n
                    assert int(u)==u
                    rows.append((a,int(u)))
        yield 'minus',(Q(0),None)+t,1,rows

from hashlib import sha256
import struct,gzip
def putq(t):
    return [None if q is None else str(q) for q in t]
def write_raw(fp,H,O,U,A):
    seq=blocks(H,O,U,A)
    p=struct.Struct(">i5B")
    digest=sha256()
    def write(b):
        fp.write(b);digest.update(b)
    def line(s):
        write(json.dumps(s,separators=(',',':')).encode('ascii')+b'\n')
    line(['paired-raw-v1',SCALE,putq(points)])
    nrow=0
    for part,b,n,rows in seq:
        line([part,putq(b),len(rows)])
        w=b''.join(p.pack(v*n,*a) for a,v in rows)
        write(w)
        nrow+=len(rows)
    assert nrow==5494440
    return digest.hexdigest()
def regenerate():
    C=W()
    assert not rawboundary(C)
    T=C.copy();T.update(same())
    checklow(T)
    zz=get2(T)
    P={ij:split(z)[0] for ij,z in zz.items()}
    M={ij:split(z)[1] for ij,z in zz.items()}
    rowcheck(P);rowcheck(M,1)
    F={k:minus_fill(t) for k,t in M.items()}
    print("anchor triples",sum(map(len,zz.values())),len({k for t in zz.values() for k in t}))
    print("tetrahedra",sum(map(len,F.values())),len({k for t in F.values() for k in t}))
    H=high(C);O=low()
    assert not high_boundary(H)
    U=verify_tri(P)
    A=rawtriple(F,M)
    print("blocks",len(H),len(O),sum(map(len,U.values())),sum(map(len,A.values())))
    print("expanded",costs(H,O,U,A))
    print("checks",safe(H,U,A))
    return H,O,U,A
if __name__=="__main__":
    if not __debug__:raise SystemExit("Run without -O.")
    from argparse import ArgumentParser
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    p=parser.parse_args().output
    H,O,U,A=regenerate()
    with p.open("xb") as file:
        with gzip.GzipFile(filename="",fileobj=file,mode="wb",compresslevel=5,mtime=0) as f:
            print("raw payload SHA256",write_raw(f,H,O,U,A))
    print("archive bytes",p.stat().st_size)
