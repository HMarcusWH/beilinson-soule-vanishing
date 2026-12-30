"""Audit the candidate using the original fixture and a second Fox action.
No import from solve. The direct evaluator walks each signed word on points.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json
from collections import Counter
from files import read
from stress import adversarial
from relators import recover
from loop import fox,assemble,unit
from obstruction import rank,aug,projected,lin,beta,both
if not __debug__:raise RuntimeError('Assertions required')
def emit(c,t,n):
    if len(set(t))!=len(t):return
    keys=[(x is None,x) for x in t]
    for j,key in enumerate(keys):
        if sum(y>key for y in keys[:j])%2:n=-n
    s=tuple(x for _,x in sorted(keys))
    c[s]+=n
    if not c[s]:del c[s]
def boundary(v):
    out=Counter()
    for t,n in v.items():
        for j in range(len(t)):
            emit(out,t[:j]+t[j+1:],n)
            n=-n
    return dict(out)
def step(g,x):
    a,b,c,d=g
    if x is None:num,den=a,c
    else:num,den=a*x+b,c*x+d
    assert num or den
    return num/den if den else None
def forward(g,t):return tuple(step(g,x)for x in t)
def invert(g):
    a,b,c,d=g
    return (d,-b,-c,a)
def walk(G,words,X):
    assert len(X)==len(words)
    out=[Counter()for g in G]
    for w,x in zip(words,X):
        test=(None,Q(0),Q(1))
        v=test
        for a in w:
            assert 0<abs(a)<=len(G)
            g=G[abs(a)-1]
            v=forward(g if a>0 else invert(g),v)
        assert v==test
        for t,n in x.items():
            u=t
            for a in w:
                i=abs(a)-1
                if a<0:
                    u=forward(invert(G[i]),u);emit(out[i],u,-n)
                else:
                    emit(out[i],u,n);u=forward(G[i],u)
            assert u==t
    return [dict(v)for v in out]
def decode(a):
    dct=Counter()
    for n,x,y,z in a:
        t=tuple(None if u=='inf' else Q(u)for u in (x,y,z))
        emit(dct,t,Q(n))
    assert len(dct)==len(a)
    return dict(dct)
def verify():
    assert hashlib.sha256(Path('pentads.csv').read_bytes()).hexdigest()=='beddd19bfce1a68594d306bbf0faf10f0f3f6b4f6a5253c06fc9bab730e2c8aa'
    C=read('pentads.csv'); G,F=adversarial(C)
    R,T,_,_=recover(G,F)
    data=json.loads(Path('solution.json').read_text())
    extra=list(map(tuple,data['words']));X=list(map(decode,data['correction']))
    assert len(G)==480 and len(R)==422 and len(extra)==57 and len(X)==479
    assert len(data['pivots'])==36
    W=T+[{}for w in extra]
    Y=list(map(boundary,F))
    assert walk(G,R,T)==Y
    assert list(map(boundary,X))==list(map(boundary,W))
    assert not any(walk(G,R+extra,X))
    print('PASS direct point action. Verified',len(X),'boundaries and',len(G),'rows on',sum(map(len,X)),'triangle terms')
    short=walk(G,R+extra[:-1],X[:-1])
    assert [i for i,v in enumerate(short)if v]==data['core']
    assert [len(v)for v in short if v]==[80]*4
    print('PASS omitting the last word leaves 320 nonzero terms on four rows')
    D=fox(G,R);L=[i for i,a in enumerate(D)if len(a)==4]
    low=[i for i in range(len(G))if i not in L]
    assert len(low)==384
    piv=[]
    for i in low:
        ((j,n),)=aug(D[i]).items()
        assert abs(n)==2 and len(R[j])==2 and all(abs(x)==i+1 for x in R[j])
        piv.append(j)
    assert len(set(piv))==384 and not (set(piv)&{j for i in L for j,g in D[i]})
    assert all(abs(a)-1 in L for w in extra for a in w)
    # Group by equality of the ORIENTED transported chain, not pointwise order.
    def image(g,f):
        x=Counter()
        for t,n in f.items():emit(x,forward(g,t),n)
        return dict(x)
    groups={u:[i for i in L if image(G[i],F[i])==image(G[u],F[i])]for u in data['core']}
    assert sorted(sum(groups.values(),[]))==L and list(map(len,groups.values()))==[24]*4
    grouped=[lin(*[(1,Y[i])for i in groups.get(j,[])])for j in range(len(G))]
    for m in [56,57]:
        D1=fox(G,R+extra[:m])
        I,P,N,v,e=projected(G,F,D1)
        assert (e=={48:-1,57:-1,69:-2} if m==56 else e=={48:-1,57:-1,69:-2,478:1})
        assert I==groups[16] and walk(G,extra[-1:],[boundary(v)])==grouped
        assert all(not lin(*[(1,aug(D1[i]))for i in block])for block in groups.values())
        A=[aug(D1[i])for i in L];B=[beta(F[i])for i in L]
        assert rank(A)[0]==rank(both(A,B))[0]==92
        A.append(e);B.append(beta(v))
        assert rank(A)[0]==36+m and rank(both(A,B))[0]==93
        print('PASS',m,'added words. Scalar rank 92, projected rank',36+m,'required 93')
    # Only now construct a six-point filling as a downstream check.
    L6,B5=assemble(C,G,F,D1,W,X,Q(2179),Q(3943))
    assert len(L6)>0
    print('PASS downstream chain equality with',len(L6),'six-tuples and',sum(map(len,B5)),'transported pentad terms')
if __name__=='__main__':verify()
