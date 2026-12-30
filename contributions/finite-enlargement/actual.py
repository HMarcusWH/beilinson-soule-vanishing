"""Recompute the Fox equations on alternating projective configurations.
A point is the unique reduced word g representing g(infinity).
"""
from raw import *
import json
from pathlib import Path
def emitAlt(out,t,m):
    if len(set(t))!=len(t):return
    s=(-1)**sum(a>b for a,b in combinations(t,2))
    out[tuple(sorted(t))]+=s*m
def bd(v):
    z=Counter()
    for c,m in v.items():
        for i in range(len(c)):z[omit(c,i)]+=(-1)**i*m
    return sparse(z)
def addmove(out,w,v,scalar):
    for t,m in v.items():
        emitAlt(out,tuple(nf(w+x)for x in t),m*scalar)
def mov(w,v):
    out=Counter();addmove(out,w,v,1)
    return sparse(out)
@cache
def simplex(c):
    if not c:return {((),):1}
    d=expand(col(c));z=Counter()
    for t,m in d.items():emitAlt(z,((),)+t,m)
    z=sparse(z)
    assert bd(z)==d
    return z
def expand(v):
    z=Counter()
    for (g,c),m in v.items():addmove(z,g,simplex(c),m)
    return sparse(z)
def displacement2(V):
    out=Counter()
    for i,v in enumerate(V,1):
        addmove(out,(slot(i),),v,1)
        out.subtract(v)
    return sparse(out)
def action(W,V,n):
    out=[Counter()for _ in range(n)]
    assert len(V)==len(W)
    for w,v in zip(W,V):
        t=v
        for i in w:
            if i>0:out[i-1].update(t)
            t=mov((slot(i),),t)
            if i<0:out[-1-i].subtract(t)
        assert v==t
        assert nf(tuple(slot(i)for i in w[::-1]))==()
    return list(map(sparse,out))
def encode(C,F,R,T,A,Q):
    words=sorted(set(v for x in [C]+F+T+Q for t in x for v in t))
    idx={w:i for i,w in enumerate(words)}
    def pack(v):return [[m]+[idx[i] for i in t] for t,m in sorted(v.items())]
    return dict(slots=allslots,old=16,points=words,C=pack(C),F=list(map(pack,F)),R=R,T=list(map(pack,T)),A=A,Q=list(map(pack,Q)))
def check(d):
    assert d['slots']==list(allslots) and d['old']==16 and len(allslots)==17
    P=[tuple(w) for w in d['points']]
    assert P==sorted(set(P)) and all(w==nf(w)for w in P)
    def unpack(v,k):
        x={tuple(P[i]for i in t):m for m,*t in v}
        assert len(x)==len(v) and all(t==tuple(sorted(set(t))) and len(t)==k and m for t,m in x.items())
        return x
    C=unpack(d['C'],5);F=[unpack(v,4)for v in d['F']]
    R=d['R'];T=[unpack(v,3)for v in d['T']]
    A=d['A'];Q=[unpack(v,3)for v in d['Q']]
    assert len(F)==16 and len(T)==len(R) and len(Q)==len(R)+len(A)
    assert all(norm(a) in S for v in [C]+F+T for t in v for w in t for a in w)
    assert bd(C)==displacement2(F)
    assert action(R,T,16)==list(map(bd,F))
    Y=list(map(bd,T))
    assert any(Y) and list(map(bd,Q))==Y+[{} for _ in A]
    assert not any(action(R+A,Q,17))
    assert any(action(R,Q[:len(R)],16))
    print('actual pentads',len(C),'faces',size(F),'triangle inputs',size(T),'edge terms',size(Y))
    print('actual correction',size(Q),'triangles',len(P),'points, zero on all 17 generator rows and all',len(Q),'boundaries correct')
    print('nonzero new row before summing',sum(sum(abs(i)==17 for i in w)*len(v) for w,v in zip(R+A,Q)),'raw terms')
def build():
    a=cells(S);r=min(json.load(open('basis.json')),key=len)
    x={a[i]:t for i,t in r}
    C,F,R,T,A,Q=generate(lap(x,E),{c:-t for c,t in prism(x,E).items()})
    return encode(expand(C),list(map(expand,F)),R,list(map(expand,T)),A,list(map(expand,Q)))
if __name__=='__main__':
    s=json.dumps(build(),separators=(',',':'),sort_keys=True)
    file=Path('fox.json')
    if file.exists():assert file.read_text()==s
    else:file.write_text(s)
    check(json.loads(s))
