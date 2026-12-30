"""Simultaneous lifts for the cubic with two coordinates and one secant.

Every calculation is over the rationals or the coordinate ring of
y^2=x^3-x+1. A rational point serves only to sort the finite labels.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).parent))
import affine_families as af
from affine_families import addto,cn,rank,combine,bd,scale,reduce_columns
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from unittest.mock import patch

# x^i y^j uses i + 64*j.  y^2=x^3-x+1.
N=64
def emul(p,q):
    acc={}
    for i,x in p.items():
        for j,y in q.items():
            assert i%N+j%N<N and i<2*N and j<2*N
            k=i+j
            if k<2*N:
                addto(acc,{k:x*y})
            else:
                k-=2*N
                addto(acc,{k+3:x*y,k+1:-x*y,k:x*y})
    return acc

def em(a,b):
    return addto(a.copy(),b,-1)

def ee(x,y):
    assert y*y==x*x*x-x+1
    return lambda v:sum(a*x**(i%N)*y**(i//N) for i,a in v.items())

def pts():
    x,y=Fraction(3),Fraction(5)
    while True:
        t=(3*x*x-1)/(2*y)
        u=t*t-2*x
        v=t*(x-u)-y
        assert v*v==u*u*u-u+1
        yield u,v
        x,y=u,v

def reg(P):
    for x,y in pts():
        ev=ee(x,y)
        if all(ev(q) for _,q in P[1:]) and len({ev(a)/ev(b) for a,b in P[1:]})==len(P)-1:
            return ev
        if x.numerator.bit_length()>170:raise ValueError("colliding labels")
    raise AssertionError()
def chord(r,s):
    assert s*s==r**3-r+1
    return ({N:1,**cn(-s)},{1:1,**cn(-r)})
def coords():
    return [({1:1},cn(1)),({N:1},cn(1))]+[chord(1,1)]
def pretty(D):
    a=rank(D['S']);return [len(D['U']),len(D['V']),len(D['Z']),a,len(D['Z'])-a]
def menus(types,paths=None):
    if paths is None: paths=coords()
    L=af.menu([])
    order=[(i,u,v) for i,typ in enumerate(types) for u,v in [(1,0),(1,1),(-1,0)][:typ]]
    for i,u,v in order:
        p,q=paths[i]
        a=addto(scale(p,u),q,v)
        L.extend([(a,q),(q,a)])
    return L
def independent(n):
    return [({9**i:1},cn(1)) for i in range(n)]
def diag(P):
    with patch.object(af,'mul',emul),patch.object(af,'at',reg(P)):
        return af.diagram(P)
def couple():
    return independent(2)+[({9:1,0:-1},{1:1,0:-1})]
def mid(t):
    return af.diagram(menus(t,couple()))
def rem(D,Z):
    piv={}
    def one(c):
        x=c.copy()
        while x:
            k=min(x)
            u=piv.get(k)
            if not u:
                piv[k]=x
                return True
            g=af.gcd(x[k],u[k])
            x=addto(scale(x,u[k]//g),u,-x[k]//g)
        return False
    for v in D:one(v)
    out=[]
    for z in sorted(Z,key=len):
        if one(z):out.append(z)
    return out


from itertools import permutations
def procheck(P,t,u,mul=emul):
    @lru_cache(None)
    def det(i,j):
        a,b=P[i]
        c,d=P[j]
        return em(mul(a,d),mul(c,b))
    def ratio(i,j,k,w):
        return mul(det(w,j),det(k,i)),mul(det(w,i),det(k,j))
    def eq(v,w):
        a,b=v
        c,d=w
        return mul(a,d)==mul(b,c)
    R=[ratio(*t[:3],s) for s in t[3:]]
    return [(v,af.sign(v)*af.sign(u)) for v in permutations(u) if all(eq(r,ratio(*v[:3],s)) for r,s in zip(R,v[3:]))]

def pairs(P,z):
    # shadow has coefficient -b/2 on t
    keep=[]
    steps=[]
    for p,b in sorted(z.items()):
        if min(p)<2:continue
        v=(0,1)+p
        for t,c in keep:
            eq=procheck(P,t,v)
            if eq:
                u,sign=eq[0]
                if c+sign*b:continue
                keep.remove([t,c]);steps.append((t,u,-c))
                break
        else:keep.append([v,b])
    assert not keep
    return steps


def neg(v):
    return scale(v,-1)
def line(v):
    return {tuple(sorted(v)):af.sign(v)} if len(set(v))==len(v) else {}
def cone(x,z):
    out={}
    for t,b in z.items():
        addto(out,line((x,)+t),b)
    return out
def inv(z):
    out={}
    for t,b in z.items():
        addto(out,line(af.invert(t)),b)
    return out
def minus(z):
    return em(z,inv(z))
def esub(v,w):
    return em(emul(v[0],w[1]),emul(v[1],w[0])),emul(v[1],w[1])
def etimes(v,w):
    return emul(v[0],w[0]),emul(v[1],w[1])
def eqp(v,w):
    return emul(v[0],w[1])==emul(v[1],w[0])
def lookup(P,v):
    for i,w in enumerate(P):
        if eqp(v,w):
            return i
    return -1
def insert(P,v):
    a=lookup(P,v)
    if a<0:
        assert v[0] and v[1]
        a=len(P)
        P.extend([v,v[::-1]])
    return a
def choices(P,t,u):
    p=t[u.index(0)]
    assert p!=0
    S=[esub(P[i],P[p]) if i else P[0] for i in t]
    for j in range(1,len(S)):
        if t[j]==p:continue
        for a in range(2,len(P)):
            m=etimes(P[a],S[j][::-1])
            Q=P.copy()
            w=tuple(insert(Q,etimes(m,s)) for s in S)
            assert w[j]==a
            yield Q,w,(p,j,a)
def onefill(P,z):
    # For one pair, W = b*(t-u). Replace t by its affine translate w
    # such that s*w is affinely equivalent to u. For two inverse pairs,
    # (1+s)(t-u) = 2*(t-u) - (1-s)(t-u). Keep the final term as well.
    front=cone(0,z)
    shadow=neg(cone(0,cone(1,z)))
    assert shadow==inv(shadow)
    tmp=minus(front)
    # tmp = 2V.  shadow = 2 W.
    assert bd(shadow)==em(scale(front,2),tmp)
    alleq=pairs(P,z)
    assert len(alleq)<=2
    t,u,b=alleq[0]
    diff=em(line(t),line(u))
    assert scale(addto(diff.copy(),inv(diff)),b)==scale(shadow,2//len(alleq))
    score=10**9
    for v1,v2,c in alleq:
        for a,k,g in [(v1,v2,c),(v2,v1,-c)]:
            perm=sorted(range(5),key=lambda j:a[j])
            a,k,g=tuple(a[j] for j in perm),tuple(k[j] for j in perm),g*af.sign(perm)
            for Q,w,opt in choices(P,a,k):
                if len(Q)<score:
                    score=len(Q)
                    best=(Q,w,opt,a,k,g)
    Q,w,opt,t,u,b=best
    diff=em(line(t),line(u))
    assert scale(addto(diff.copy(),inv(diff)),b)==scale(shadow,2//len(alleq))
    if len(alleq)==2:
        # b(d t - d u) + b s(d t - d u)
        adjust=scale(em(scale(line(w),2),diff),b)
    else:
        assert scale(diff,b)==shadow
        adjust=scale(line(w),b)
    y=addto(tmp,minus(bd(adjust)))
    assert bd(y)==scale(z,2) and inv(y)==neg(y)
    return Q,y,(t,u,b,w,opt)
def allfill():
    P=menus([3]*3)
    D=diag(P)
    Z=rem(D['S'],D['Z'])
    assert len(Z)==12
    Y=[]
    details=[]
    for z in Z:
        size=len(P)
        P,y,opt=onefill(P,z)
        assert len(P)-size<=4
        details.append(dict(projective=opt,cycle=dump(z),twice_lift=dump(y)))
        Y.append(y)
    print('total',len(P))
    with patch.object(af,'mul',emul),patch.object(af,'at',reg(P)):
        orbs=af.affine(P)
        for y in Y:
            assert not combine({t:orbs(t) for t in y},y)
        V=D['V']+Y
        B={t:orbs(t) for v in V for t in v}
        assert all(not combine(B,v) for v in V)
    assert len(P)==54
    record("lifts",dict(labels=P,witnesses=details))
    return P,D,Z,Y,dict(V=V,S=[bd(v) for v in V],B=B)

def cnt(P,D):
    A=D["A"]
    non={}
    const={}
    for t,col in A.items():
        if not col:continue
        i,j,k=t
        p,q=etimes(esub(P[k],P[i]),esub(P[j],P[i])[::-1])
        assert p and q
        a=next(iter(q))
        f=next(iter(col))
        c=scale(p,q[a])==scale(q,p.get(a,0))
        assert f not in (non if c else const)
        (const if c else non).setdefault(f,[]).append(t)
    assert len(const)==2
    mixed=[v for v in D["N"] if max(next(iter(v)))>=6]
    cols=[{**{(i,):b for i,b in combine(A,v).items() if i in non},**{t:b for t,b in bd(v).items() if max(t)>=6}} for v in mixed]
    print('rel',len(mixed),rank(cols),len(mixed)-rank(cols),'total-base',len(D['Z'])-5)
    return cols

# Project the mixed complex to the terms containing all n names.
def tops(n,data):
 P=menus([data]*n,independent(n))
 def top(t):return len({(i-6)//(2*data) for i in t if i>=6})==n
 orbit=af.affine(P)
 def cut(j):
    A={t:orbit(t) for t in combinations(range(len(P)),j) if top(t)}
    N=[u for t in A if (u:=af.anti(t)) and min(u)==t]
    cols=[combine(A,z) for z in N]
    r,k=reduce_columns(cols)
    assert r==af.cert_rank("mixed"+str(n)+"-a"+str(j),cols)
    both=[combine(N,w) for w in k]
    assert all(not combine(A,z) for z in both)
    return both
 U=cut(3);V=cut(4)
 proj=lambda l:[{t:v for t,v in z.items() if top(t)} for z in l]
 S=proj([bd(y) for y in V])
 b=rank(S)
 dz=rank(proj([bd(x) for x in U]))
 print(n,data,'U3/U4',len(U),len(V),'rank',b,'coker',len(U)-b,'closed gap',len(U)-b-dz)
 assert b==af.cert_rank("mix"+str(n)+"-b",S)
 assert dz==af.cert_rank("mix"+str(n)+"-z",proj([bd(x) for x in U]))
 assert (len(U),len(V),b,dz)=={2:(46,110,42,4),3:(16,136,16,0)}[n]
 assert rank(S+U)==len(U)
 assert all(not x for x in proj([bd(y) for y in S]))
 return U,V,S

import json
from argparse import ArgumentParser

def dump(v):
    return [list(t)+[b] for t,b in sorted(v.items())]

def record(name,d):
    path=af.folder/(name+'.data')
    b=json.dumps(d,sort_keys=True,separators=(',',':')).encode()
    if af.replay:
        assert path.read_bytes()==b
    else:
        path.write_bytes(b)

def verify_stage(name,D,stats):
    assert pretty(D)==stats
    for j,N,K,V in [(3,"N","J","U"),(4,"M","K","V")]:
        r=af.cert_rank(name+"-a"+str(j),D[K])
        assert r+len(D[V])==len(D[N])
    assert len(D['U'])-af.cert_rank(name+"-del",D["dU"])==len(D["Z"])
    assert af.cert_rank(name+"-z",D["Z"])==len(D["Z"])
    assert af.cert_rank(name+"-b",D["S"])==stats[3]
    print(name,stats,flush=True)

def specialize(name,A,B,residual):
    for X in ['V','Z']:
        assert rank(A[X]+B[X])==len(B[X])
    extra=rem(A['Z']+B['S'],B['Z'])
    assert len(extra)==residual
    af.solve(name+'-relative',dict(S=A['Z']+B['S']),B['Z'],residual)
    af.solve(name+'-survive',B,A['Z'],len(A['Z'])-rank(A['S']))

def run():
    P,D,Z,Y,F=allfill()
    G=af.diagram(menus([3]*3,independent(3)))
    M=mid([3]*3)
    verify_stage('free',G,[302,597,249,240,9])
    verify_stage('secant',M,[304,597,250,240,10])
    verify_stage('curve',D,[329,641,268,256,12])
    specialize('first',G,M,1)
    specialize('second',M,D,2)
    af.solve("lift",F,D["Z"],0)
    assert rank(D['S']+Z)==268
    raw=cnt(P[:24],D)
    assert len(raw)-af.cert_rank("oneblock",raw)==263
    assert af.cert_rank('project', [{t:b for t,b in z.items() if max(t)>=6} for z in D['Z']])==263
    tops(2,3)
    tops(3,3)
    print("finished",len(list(af.folder.glob("*.json"))),"RE2 certificates",flush=True)

if __name__=="__main__":
    cmd=ArgumentParser(description=__doc__)
    cmd.add_argument("--out",type=Path,required=True)
    cmd.add_argument("--engine",type=Path,required=True)
    cmd.add_argument("--native",type=Path)
    cmd.add_argument("--replay",action="store_true")
    args=cmd.parse_args()
    sys.path.insert(0,str(args.engine.resolve()/"companions"/"mcp"/"src"))
    from encabulator_mcp import linear as L
    from encabulator_mcp.failures import ToolFailure,Code
    import os
    af.L,af.ToolFailure,af.Code=L,ToolFailure,Code
    af.replay,af.folder=args.replay,args.out
    if af.replay:
        os.environ.update(ENCABULATOR_LINEAR="",ENCABULATOR_NATIVE="")
    else:
        if args.native:
            os.environ["ENCABULATOR_NATIVE"]=str(args.native.resolve(strict=True))
        af.folder.mkdir()
    run()
