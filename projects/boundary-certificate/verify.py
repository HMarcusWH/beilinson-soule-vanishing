"""Audit the literal paired configurations without running the search.
Ordinary Python 3.11 or later, standard library. Run without -O.
"""
from functools import cache
from pathlib import Path
from itertools import permutations, combinations
from fractions import Fraction as Q
from math import prod
from collections import Counter
import json,csv,gzip,struct,hashlib
from argparse import ArgumentParser

if not __debug__:
    raise SystemExit("Run without -O.")
HOME=Path(__file__).resolve().parent
X=(None,*map(Q,[0,1,17,59,137]))
Y=tuple(range(6))
SCALE=240
def clean(c):return Counter({k:v for k,v in c.items() if v})
def omit(s,i):return s[:i]+s[i+1:]
def sign(p):return (-1)**sum(x>y for x,y in combinations(p,2))
def pairs(a):return tuple(combinations(a,2))
def det(a,b):
    if a is None:return Q(1)
    if b is None:return Q(-1)
    return a-b
def normalize(p):
    a,b,c,*q=p
    return tuple(det(z,b)*det(c,a)/(det(z,a)*det(c,b)) for z in q)
def ratio(a,b,t):return det(X[t],X[a])/det(X[t],X[b])
def asq(row):
    t=tuple(Q(c) if c is not None else None for c in row)
    assert len(set(t))==len(t)
    return t
def raw(path):
    f=gzip.open(path,"rb")
    header=f.readline();flag,scale,pts=json.loads(header)
    assert flag=="paired-raw-v1" and scale==SCALE
    global points
    points=asq(pts);assert points[:6]==X
    def seq():
        h=hashlib.sha256(header)
        p=struct.Struct(">i5B")
        with f:
            while line:=f.readline():
                h.update(line)
                tag,B,n=json.loads(line)
                b=asq(B)
                assert len(b)==5 and type(n)==int and 0<n<100000
                chunk=f.read(n*p.size)
                h.update(chunk)
                assert len(chunk)==n*p.size
                yield tag,b,1,[(t[1:],t[0]) for t in p.iter_unpack(chunk)]
        print("raw payload SHA256",h.hexdigest(),flush=True)
    return seq()

# Expansion audit. No dependency on reduction routines.
def input_list():
    for missing in range(6):
        s=omit(tuple(range(6)),missing)
        for p in permutations(range(5)):
            order=tuple(s[i] for i in p)
            for tag,pi,m in [('4',(0,2,3,4,1),1),('23',(1,2,0,4,3),-2),('2',(0,1,2,4,3),3)]:
                r=tuple(X[order[i]] for i in pi)
                yield (missing,p,tag),order,r,m*(-1)**missing*sign(p)
def check_csv(path):
    rows=[]
    for (j,p,tag),I,B,n in input_list():
        if tag=='2':continue
        rows.append((j,''.join(map(str,p)),tag,n,*normalize(tuple(X[i] for i in I)),*normalize(B)))
    with open(path,newline='') as f:
        rd=csv.reader(f)
        assert next(rd)==['deleted','word','family','coefficient','u0','v0','u1','v1']
        assert list(rd)==[list(map(str,k)) for k in rows]
    print('input',len(rows),'ordered terms, every CSV field equal',flush=True)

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

# Cross-check the archived affine residual in signed divisor coordinates.
def monomial(values):
    ex=Counter();s=0
    for a in values:
        assert a
        if a==-1:s^=1
        elif a!=1:ex[min(a,1/a)]+=1 if a<1/a else -1
    return (s,tuple(sorted(clean(ex).items())))
def label_values(u,v,U,V):
    a,b,c,d,g=U/u,(1-U)/(1-u),(1-V)/(1-v),V/v,(U-V)/(u-v)
    X=((a,),(c,),(a,c,b,1/g),(a,c,d,1/g),(b,d,1/g),(b,d))
    Y=(1/a,1/c,1/b,1/d,g)
    return [monomial(x+y+Y) for x,y in combinations(X,2)]
def affine_residual(path):
    z=Counter()
    for (_,_,tag),I,B,n in input_list():
        if tag=='2':continue
        for signbit,m in label_values(*normalize(tuple(X[i] for i in I)),*normalize(B)):
            iv=tuple((a,-k) for a,k in m)
            if iv!=m:z[signbit,min(m,iv)]+=n if m<iv else -n
    z=clean(z)
    with path.open(newline='') as f:
        seen=set()
        for row in list(csv.reader(f))[1:]:
            a,b,c,t=row
            m=tuple((Q(w),int(k)) for w,k in (p.split("^") for p in t.split()))
            r=int(c),m
            assert r not in seen and z[r]==int(a) and int(a)
            seen.add(r)
            assert (-1)**int(c)*prod(v**k for v,k in m)==Q(b)
    assert len(z)==len(seen)==5400
    print("affine rows",len(z),"all coefficients and labels agree",flush=True)

# Symbolic norm-one lifts. A word records the sign and the nine exponents.
def linword(word):
    return tuple([(-1)**sum(t==-1 for t in word)] +
        [sum((v==t)-(v==1/t) for v in word) for t in DIO.values()])
def mul(*p):
    return (prod(y[0] for y in p),)+tuple(sum(y[k] for y in p) for k in range(1,10))
def inv(x):
    return (x[0],)+tuple(-y for y in x[1:])
def minus(x):
    return (-x[0],)+x[1:]
def residue(x):
    return x[0]*prod(v**n for v,n in zip(DIO.values(),x[1:]))
def odd(c,x,k):
    r=inv(x)
    if r!=x:c[min(r,x)]+=k if r>x else -k
def phi(z):
    x=linword(word(z))
    assert residue(x)==z
    return x
def transposition():
    w=Counter()
    n=0
    triples=Counter()
    examples=[]
    for (_,_,kind),I,B,m in input_list():
        if kind!='2':continue
        u,v=normalize(tuple(X[i] for i in I))
        assert normalize(B)==(v,u)
        s=phi(v/u);t=phi((1-v)/(1-u));h=mul(t,inv(s))
        assert h==phi((1-v)*u/((1-u)*v))
        a=residue(s);b=residue(t)
        assert a*(1-b)/(a-b)==v and (1-b)/(a-b)==u
        x=(s,inv(t),minus(s),minus(inv(t)),minus(h),h)
        assert mul(*x)==(-1,)+(0,)*9
        z=Counter()
        for i,j in pairs(range(6)):
            r=minus(mul(x[i],x[j]))
            assert residue(r)!=1
            odd(z,r,1)
        y=Counter()
        for r,k in ((s,-1),(t,1),(h,-1)):
            assert residue(r)**2!=1
            odd(y,r,k*2);odd(y,minus(r),k*2);odd(y,mul(r,r),-k)
        assert clean(z)==clean(y)
        w.update({r:m*k for r,k in z.items()})
        triples[s,t]+=m;n+=1
        if n==1:examples.append((s,t))
    assert n==720 and not clean(w)
    return dict(pentads=n,occurrences=15*n,inputs=len(triples),distinct=len(w),rows=len(clean(w)),example=examples)

def key_cr(q,keys):
    x=normalize(q)[0]
    assert x and x!=1
    return keys.setdefault(x,len(keys))
def analyze(stream,verbose=True):
    # All checks use exact tuples. Coordinates are assigned injective integer names.
    keys={};table={}
    @cache
    def good5(t):
        return tuple(key_cr(omit(t,i),keys) for i in range(5))
    @cache
    def shape(s):
        ds=[]
        for i in range(5):
            x=normalize(omit(s,i))[0]
            ds.append(min(x,1/x,1-x,1/(1-x),1-1/x,x/(x-1)))
        assert len(set(ds))==5,(s,ds)
        return tuple(sorted(range(5),key=ds.__getitem__))
    @cache
    def name(B):
        q=normalize(B)
        return table.setdefault(q,len(table))
    @cache
    def canon(A):
        assert len(A)==len(set(A))==5
        a=tuple(points[i] for i in A)
        s=tuple(sorted(A))
        r=shape(tuple(points[i] for i in s))
        h=tuple(A.index(s[j]) for j in r)
        u=name(tuple(a[j] for j in h))
        assert u<2**32
        return h,u,sign(h),tuple(omit(A,i) for i in range(5)),good5(a)
    @cache
    def scode(B,h):
        v=name(tuple(B[i] for i in h))
        assert v<2**32
        return v
    def change(d,k,n):
        v=d.get(k,0)+n
        if v:d[k]=v
        elif k in d:del d[k]
    E={};target={};adjust={}
    for info,a,b,n in input_list():
        h,u,s,_,tests=canon(a)
        assert all(x!=y for x,y in zip(tests,good5(b)))
        key=(u<<32)+scode(b,h)
        # Input z is the two archived families. q is the transposition part.
        # adjustment = l(z) - pi l(z) - pi q, in the ordered normalized basis.
        change(adjust,key,-s*n*SCALE)
        if info[2]!='2':
            orig=(name(tuple(points[i] for i in a))<<32)+name(b)
            change(adjust,orig,n*SCALE)
            change(target,orig,n*SCALE)
    E.update(adjust)
    for k,m in target.items():change(E,k,-m)
    start=len(E)
    if verbose:print('input with transpositions, signed orbits',start,flush=True)
    counts=Counter();current=None;d={};sizes={}
    for part,b,n,rows in stream:
        if current!=part and current is not None:
            if verbose:print(current,counts[current],'raw ordered face residual',sum(map(len,d.values())),'remaining endpoint entries',len(E),flush=True)
            assert all(not x for x in d.values())
            sizes[current]=len(E)
            d={}
        current=part
        assert n and len(set(b))==5
        u0,u1,u2,u3,u4=good5(b)
        d0,d1,d2,d3,d4=(d.setdefault(omit(b,i),{}) for i in range(5))
        counts[part]+=len(rows)
        for a,w in rows:
            h,u,s,faces,(t0,t1,t2,t3,t4)=canon(a)
            assert w and t0!=u0 and t1!=u1 and t2!=u2 and t3!=u3 and t4!=u4
            k=(u<<32)+scode(b,h)
            c=n*w
            change(E,k,s*c)
            change(d0,faces[0],c)
            change(d1,faces[1],-c)
            change(d2,faces[2],c)
            change(d3,faces[3],-c)
            change(d4,faces[4],c)
    if verbose:print(current,counts[current],'raw ordered face residual',sum(map(len,d.values())),'remaining endpoint entries',len(E),flush=True)
    assert all(not x for x in d.values())
    sizes[current]=len(E)
    assert not E
    assert sum(counts.values())==5494440
    return dict(counts=dict(counts),pairs=sum(counts.values()),faces=5*sum(counts.values()),
                signed=start,ordered=len(target),remaining=sizes,normalized=len(table),first_sets=shape.cache_info().currsize)

def verify(p):
    check_csv(HOME/"paired-endpoints.csv")
    affine_residual(HOME/"paired-residual.csv")
    print("transpositions",transposition(),flush=True)
    print("verified",analyze(raw(p)),flush=True)

if __name__=="__main__":
    arg=ArgumentParser(description=__doc__)
    arg.add_argument("archive",nargs="?",type=Path,default=HOME/"raw.dat.gz")
    verify(arg.parse_args().archive)
