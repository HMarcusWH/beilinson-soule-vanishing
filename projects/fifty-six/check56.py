"""Stand-alone exact checker for the minimum of 56.
The proof of the word constructors appears in the paper. No generator module is imported.
"""
from fractions import Fraction as Q
from math import gcd,lcm,isqrt
from collections import defaultdict,Counter
from itertools import permutations,combinations
from functools import lru_cache,cache
from pathlib import Path
import json,csv,hashlib,sys
if not __debug__:raise RuntimeError('Assertions required')
def load(p):return json.loads(Path(p+'.json').read_bytes())
E=1,0,0,1
def red(a,b,c,d):
    assert a*d!=b*c
    v=(a,b,c,d);first=next(x for x in v if x)
    scale=lcm(*(x.denominator for x in v))
    v=[(scale//x.denominator)*x.numerator for x in v]
    t=gcd(*v)*(1 if first>0 else -1)
    return tuple(i//t for i in v)
@lru_cache(150000)
def times(x,y):
    if x==E:return y
    if y==E:return x
    a,b,c,d=x;u,v,w,t=y
    return red(a*u+b*w,a*v+b*t,c*u+d*w,c*v+d*t)
@cache
def back(x):
    a,b,c,d=x
    return red(d,-b,-c,a)
def mult(xs):
    g=E
    for x in xs:g=times(g,x)
    return g
def power(g,n):
    assert n>=0
    a,b,c,d=g
    # In a scalar multiple of 1+N with N^2=0, (1+N)^n=1+nN.
    if n.bit_length()>18:
        tr=a+d
        assert tr and tr**2==4*(a*d-b*c)
        return red(tr*(1-n)+2*n*a,2*n*b,2*n*c,tr*(1-n)+2*n*d)
    y=E
    for k in bin(n)[2:]:
        y=times(y,y)
        if k=='1':y=times(y,g)
    return y
def letter(G,i):
    assert isinstance(i,int) and 1<=abs(i)<=len(G)
    a=G[abs(i)-1]
    return a if i>0 else back(a)
def usual(G,w):return mult(letter(G,i) for i in w)
def chrono(G,w):return usual(G,reversed(w))
def reversed_word(w):return [-i for i in reversed(w)]
def program(G,ops):
    tab=[]
    for op,*v in ops:
        if op=='g':
            j,=v;assert 1<=j<=len(G);x=G[j-1]
        else:
            assert all(0<=j<len(tab) for j in (v if op=='m' else v[:1]))
            if op=='m':x=mult(tab[j] for j in v)
            elif op=='p':
                j,n=v;x=power(tab[j],n)
            else:
                j,=v;assert op=='i';x=back(tab[j])
        tab.append(x)
    return tab
def sparse(v):return {x:n for x,n in v.items() if n}
def lin(*pairs):
    result=defaultdict(int)
    for k,v in pairs:
        for i,m in v.items():result[i]+=k*m
    return sparse(result)
def fox(G,w):
    # Letters in application order.
    y=E;A=Counter()
    for i in w:
        x=times(letter(G,i),y)
        A[abs(i)-1,y if i>0 else x]+=1 if i>0 else -1
        y=x
    assert y==E
    return sparse(A)
def hom(G,w):
    return fox(G,reversed(w))
def verify_changes(G,extra,programs,changes):
    old=program(G,programs['old'])
    slots=programs['order']
    assert len(set(slots))==len(slots)==9 and all(0<=j<56 for j in slots)
    H=[old[i] for i in programs['conjugators']];assert len(H)==len(slots)
    K=[];k=[]
    for h,j in zip(H,slots):
        w=extra[j]
        assert len(w)==4 and w[:2]==w[2:] and w[0]>0>w[1]
        x=chrono(G,w[:2]);K.append(x)
        assert x!=E and times(x,x)==E
        k.append(mult([back(h),x,h]))
    new=program(k,programs['new'])
    A=[new[i] for i in programs['spelling']]
    labels=changes['names']
    assert len(A)==len(labels)==len({tuple(x) for x in labels})
    core={}
    for i,(tag,*v) in enumerate(labels,1):
        if tag=='s':
            j,=v;core[i]=j;g=G[j-1]
        elif tag=='n':g=red(-1,0,0,1)
        elif tag=='d':g=red(4,0,0,1)
        else:
            q,=map(Q,v);assert tag in ('u','l')
            g=red(1,q,0,1) if tag=='u' else red(1,0,q,1)
        assert A[i-1]==g
    target=changes['target']
    w=extra[-1]
    assert [core[abs(i)]*(1 if i>0 else -1) for i in reversed(target)]==w[3:]+w[:3]
    assert chrono(G,w)==E
    # Compare every group-ring coefficient, BEFORE substitution in the old slots.
    rel=[hom(A,v) for v in changes['cycles']]
    mov=[usual(A,v) for v in changes['shifts']]
    denom=lcm(*(Q(c).denominator for _,_,c in changes['terms']))
    res=defaultdict(int)
    for j,k0,c in changes['terms']:
        t=Q(c)*denom;assert t.denominator==1 and t
        for (i,g),m in rel[j].items():
            res[i,times(g,mov[k0])]+=m*t.numerator
            res[i,g]-=m*t.numerator
    goal=hom(A,target)
    assert sparse(res)=={x:n*denom for x,n in goal.items()},'group-ring defect'
    print('programs',len(old),len(new),'macros',len(A),'cycles',len(rel),'shifts',len(mov),'terms',len(changes['terms']),'denominator',denom)
    return slots,H,K,k,denom
def act(g,x):
    a,b,c,d=g
    if x is None:return Q(a,c) if c else None
    f=x.numerator;e=x.denominator
    return Q(a*f+b*e,c*f+d*e) if c*f+d*e else None
def point(x):return None if x is None or x=='inf' else Q(x)
def key(x):return (x is None,x)
def sign(t):return (-1)**sum(key(x)>key(y) for x,y in combinations(t,2))
def orient(t):
    if len(set(t))!=len(t):return 0,()
    return sign(t),tuple(sorted(t,key=key))
def vec(rows):
    v=defaultdict(int)
    for x,t in rows:
        s,a=orient(t)
        if s:v[a]+=x*s
    return sparse(v)
def decode(rows):
    r=vec((Q(n),tuple(map(point,t))) for n,*t in rows)
    assert len(r)==len(rows)
    return r
def omit(t,i):return t[:i]+t[i+1:]
def boundary(v):return vec((n*(-1)**i,omit(t,i)) for t,n in v.items() for i in range(len(t)))
def move(g,v):return vec((n,tuple(act(g,x) for x in t)) for t,n in v.items())
def apply(D,V,n):
    assert len(D)==len(V)
    out=[Counter() for _ in range(n)]
    for col,v in zip(D,V):
        if not v:continue
        for (i,g),b in col.items():
            for t,m in v.items():
                s,a=orient(tuple(act(g,x) for x in t))
                assert s
                out[i][a]+=s*m*b
    return list(map(sparse,out))
def delta(G,F):
    assert len(G)==len(F)
    return lin(*[(1,lin((1,move(g,f)),(-1,f))) for g,f in zip(G,F)])
def det(x,y):
    if x is None:return Q(1)
    if y is None:return Q(-1)
    return x-y
def cr(t):
    a,b,c,d=t
    return det(a,c)*det(b,d)/(det(a,d)*det(b,c))
def orbit(t):
    x=cr(t);return min(x,1/x,1-x,1/(1-x),x/(x-1),(x-1)/x)
def candidate(u,v):
    # Reconstruct the projectivity by interpolation in homogeneous coordinates.
    def basis(t):
        a,b,c=t[:3]
        def p(x):return (1,0) if x is None else (x,1)
        i,j=p(a);k,l=p(b)
        return red(i*det(c,b),k*det(a,c),j*det(c,b),l*det(a,c))
    h=times(basis(v),back(basis(u)))
    assert tuple(act(h,x) for x in u)==tuple(v)
    return h
def input_check(G,F,C):
    src=Path('pentads.csv')
    assert hashlib.sha256(src.read_bytes()).hexdigest()=='beddd19bfce1a68594d306bbf0faf10f0f3f6b4f6a5253c06fc9bab730e2c8aa'
    with src.open() as f:raw=list(csv.reader(f))[1:]
    assert C==decode(raw) and len(C)==192
    incidence=defaultdict(list)
    for m,*t in raw:
        t=tuple(map(point,t))
        for i in range(5):
            u=omit(t,i)
            incidence[orbit(u)].append((u,Q(m)*(-1)**i))
    assert len(incidence)==len(G)==len(F)==480
    for i,ends in enumerate(incidence.values()):
        (u,m),(v,n)=ends;assert F[i]=={u:-m}
        opts=[]
        for t in permutations(v):
            if sign(t)*n!=-m or cr(u)!=cr(t):continue
            g=candidate(u,t)
            if g!=E:opts.append(g)
        assert G[i]==opts[i%len(opts)]
def primes(b):
    return [p for p in range(2,b+1) if all(p%i for i in range(2,isqrt(p)+1))]
pr=primes(503)
def vall(x):
    assert x
    z={}
    for n,s in [(abs(x.numerator),1),(x.denominator,-1)]:
        for p in pr:
            while n%p==0:z[p]=z.get(p,0)+s;n//=p
    return z
def omega(f):
    v=Counter()
    for t,b in f.items():
        a=cr(t)
        for x,m in vall(a).items():
            for y,n in vall(1-a).items():
                if x!=y:v[min(x,y),max(x,y)]+=b*m*n*(1 if x<y else -1)
    return sparse(v)
def rank(rows):
    B={}
    for row in rows:
        v={i:Q(n) for i,n in row.items() if n}
        while v:
            k=min(v)
            if k not in B:
                B[k]={j:n/v[k] for j,n in v.items()}
                break
            v=lin((1,v),(-v[k],B[k]))
    return len(B)
def matrix_data(D,F):
    A=[Counter() for f in F];shape=Counter()
    for j,w in enumerate(D):
        for (i,g),n in w.items():A[i][j]+=n;shape[i]+=1
    I=[i for i in range(len(F)) if shape[i]==4]
    X=[sparse(A[i]) for i in I]
    Y=[omega(F[i]) for i in I]
    Z=[{**{(0,j):n for j,n in a.items()},**{(1,j):n for j,n in b.items()}} for a,b in zip(X,Y)]
    assert len(I)==96 and rank(X)==36 and rank(Y)==92 and rank(Z)==92
    print('96 rows, old augmentation rank 36, valuation rank 92, deficit 56')
    return X,Y
def read_stress():
    s=load('stress')
    G=[red(*map(Q,x)) for x in s['G']]
    F=list(map(decode,s['F']));C=decode(s['C'])
    initial=s['previous']
    R=s['R'][:initial];T=list(map(decode,s['T'][:initial]))
    assert len(T)==len(R)==initial==422
    return s,G,F,C,R,T
def load_result(G,F,R,T):
    sol=load('solution');extra=sol['words']
    assert len(extra)==57
    D=[fox(G,w) for w in R+extra];Y=list(map(boundary,F))
    assert apply(D[:len(R)],T,len(G))==Y
    Q0=list(map(decode,sol['correction']))
    T0=T+[{} for w in extra]
    assert len(Q0)==len(T0)
    V=[lin((1,t),(-1,q)) for t,q in zip(T0,Q0)]
    assert not any(map(boundary,V))
    assert apply(D,V,len(G))==Y
    return extra,D,Y,V
def compressed(G,F,R,T,verbose=True):
    extra,D,Y,V=load_result(G,F,R,T)
    p=load('programs');c=load('changes')
    slots,H,K,k,n=verify_changes(G,extra,p,c)
    # Rotate the surface word. Test the transport direction symbolically.
    w=extra[-1]
    a=chrono(G,w[:3]);Drot=fox(G,w[3:]+w[:3])
    assert {(i,times(g,a)):m for (i,g),m in Drot.items()}==D[-1]
    W=move(a,V[-1]);assert not boundary(W)
    V0=V[:-1];changed=[]
    for j,h,r,l in zip(slots,H,K,k):
        i=len(R)+j
        v=V[i];A=D[i]
        assert move(r,v)==v
        assert {(s,times(u,r)):m for (s,u),m in A.items()}==A
        x=move(h,W)
        t=lin((1,v),(1,x),(-1,move(r,x)))
        assert not boundary(t)
        assert apply([A],[t],len(G))==apply([A],[v],len(G))
        y=move(back(h),lin((Q(1,2),t),(-Q(1,2),move(r,t))))
        assert y==lin((1,W),(-1,move(l,W)))
        assert y
        V0[i]=lin((Q(1,2*n),t))
        changed.append(i)
    assert len(changed)==len(set(changed))==9
    # Actual new relation words use 2n times the old columns on these rows.
    # The additional operator sum is Drot W by the certified group-ring
    # identity and the prefix telescope, not an extra relation slot.
    vv=[lin((2*n,t)) if i in changed else t for i,t in enumerate(V0)]
    assert apply(D[:-1]+[Drot],vv+[W],len(G))==Y
    Q1=[lin((1,t),(-1,v)) for t,v in zip(T+[{} for j in extra[:-1]],V0)]
    assert len(V0)==len(Q1)==478
    assert list(map(boundary,Q1))==list(map(boundary,T))+[{}]*56
    print('verified compressed repair',len(Q1),'boundary equations',len(G),'rows. Closed transformed coefficients',sum(map(len,V0)),'triangles')
    return V0,Q1,n
def write_q(Q1):
    def enc(v):
        def a(x):return 'inf' if x is None else str(x)
        return [[str(n)]+[a(u) for u in t] for t,n in v.items()]
    p=Path('correction56.json')
    if p.exists():
        z=[decode(v) for v in json.loads(p.read_bytes())];assert z==Q1
    else:p.write_bytes(json.dumps([enc(v) for v in Q1],separators=(',',':')).encode())
def check(extra_tests=False):
    s,G,F,C,R,T=read_stress()
    input_check(G,F,C)
    assert delta(G,F)==boundary(C)
    old=[fox(G,w) for w in R]
    matrix_data(old,F)
    v,q,n=compressed(G,F,R,T)
    write_q(q)
    print('PASS 56 new words. No new generators.')
if __name__=="__main__":check()
