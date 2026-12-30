"""Oriented cubical chains before taking coinvariants. Words in products are in
ordinary matrix order. Signed Fox slots are in chronological order.
"""
from cubes import *
from collections import defaultdict
from functools import lru_cache
from itertools import chain
S=(1,2,3,4)
E=L[5]
old=tuple(a for i in S for a in L[i] if a<neg(a))
allslots=old+(E[0],)
def inverse(w):return tuple(neg(a) for a in reversed(w))
@lru_cache(120000)
def nf(w):
    # Square exchange and inverse cancellation. Each step decreases length
    # or the inversion number of the colour list.
    a=list(w);i=0
    while i+1<len(a):
        u,v=a[i:i+2]
        if v==neg(u):del a[i:i+2]
        elif norm(u)>norm(v):a[i:i+2]=[across(neg(u),v),neg(across(v,neg(u)))]
        else:i+=1;continue
        i=max(i-1,0)
    return tuple(a)
def slot(i):
    assert i and abs(i)<=len(allslots)
    a=allslots[abs(i)-1]
    return a if i>0 else neg(a)
def letter(a):
    assert norm(a) in S
    return old.index(a)+1 if a in old else -1-old.index(neg(a))
@cache
def spelling(a):
    if norm(a) in S:return (letter(a),)
    paths={E[0]:(23,),neg(E[0]):(-23,)}
    queue=deque(paths)
    while queue:
        d=queue.popleft()
        for b in chain.from_iterable(L[i]for i in S):
            nxt=neg(across(b,neg(d)))
            if nxt in paths:continue
            z=across(neg(d),b)
            w=(letter(b),)+paths[d]+(-letter(z),)
            assert nf(tuple(slot(i)for i in reversed(w)))==(nxt,)
            paths[nxt]=w
            queue.append(nxt)
    assert set(paths)==set(E)
    return paths[a]
@cache
def oriented(c):
    # Canonical orbit rep and the word carrying its corner to the chosen corner.
    # Return g,s,r with [1,c] = s [g,r], so g is the location of r's base in c.
    if c in located:return located[c]
    o={c:((),1)}
    for i in range(len(c)):
        q={flip(b,i):(w+(b[i],),-s) for b,(w,s) in o.items()}
        assert not q.keys()&o.keys()
        o.update(q)
    r=min(o);u,v=o[r]
    for b,(w,s) in o.items():
        located[b]=(nf(inverse(w)+u),s*v,r)
        assert canonical(b)==(r,s*v)
    return located[c]
located={}
def faces(c):
    for i,a in enumerate(c):
        lo=omit(c,i);hi=shift(lo,a)
        yield (),lo,(-1)**(i+1)
        yield (a,),hi,(-1)**i
@cache
def col(c):
    z=Counter()
    for u,b,t in faces(c):
        w,s,r=oriented(b)
        z[nf(u+w),r]+=s*t
    return sparse(z)
def deriv(x):
    out=Counter()
    for (g,c),m in x.items():
        for (h,b),s in col(c).items():out[nf(g+h),b]+=m*s
    return sparse(out)
def minus(x,y):
    t=Counter(x);t.subtract(y);return sparse(t)
def coin(x):
    t=Counter()
    for (g,c),m in x.items():t[c]+=m
    return sparse(t)
def lift(x):return {((),c):m for c,m in x.items()}
def delta(V):
    t=Counter()
    for i,v in enumerate(V,1):
        for (g,c),m in v.items():
            t[nf((slot(i),)+g),c]+=m;t[g,c]-=m
    return sparse(t)
def displacement(x,n):
    assert not coin(x)
    out=[Counter()for _ in range(n)]
    for (g,c),m in x.items():
        h=()
        for a in reversed(g):
            for i in spelling(a):
                assert abs(i)<=n
                k=nf((slot(i),)+h)
                out[abs(i)-1][h if i>0 else k,c]+=m if i>0 else -m
                h=k
        assert h==g
    out=list(map(sparse,out))
    assert delta(out)==x
    return out
def apply(words,V,n):
    assert len(words)==len(V)
    out=[Counter() for _ in range(n)]
    for w,v in zip(words,V):
        g=()
        for i in w:
            assert 0<abs(i)<=n
            h=nf((slot(i),)+g)
            for (p,c),m in v.items():out[abs(i)-1][nf((g if i>0 else h)+p),c]+=m if i>0 else -m
            g=h
        assert not g
    return list(map(sparse,out))
def extract(V):
    assert not delta(V)
    graph=defaultdict(dict)
    for i,v in enumerate(V,1):
        for (g,c),m in v.items():
            h=nf((slot(i),)+g)
            if m>0:graph[g,c][(h,c),i]=m
            else:graph[h,c][(g,c),-i]=-m
    terms=defaultdict(Counter)
    while graph:
        p=next(iter(graph));seen={};path=[]
        while p not in seen:
            seen[p]=len(path)
            a=next(iter(graph[p]))
            path.append((p,a));p=a[0]
        path=path[seen[p]:];m=min(graph[v][a]for v,a in path)
        for v,a in path:
            graph[v][a]-=m
            if graph[v][a]==0:del graph[v][a]
            if not graph[v]:del graph[v]
        w=tuple(a[1] for v,a in path)
        terms[w][p]+=m
    words=list(terms);coefs=[dict(terms[w]) for w in words]
    assert apply(words,coefs,len(V))==V
    return words,coefs
def size(V):return sum(map(len,V))
def generate(z,B):
    C=lift(z)
    assert not boundary(z)
    F=displacement(deriv(C),22)
    R,T=extract(list(map(deriv,F)))
    print('input',len(C),'4-cubes',len(F),'old slots',size(F),'faces',len(R),'words',size(T),'terms')
    assert not deriv(deriv(C))
    # Input fixed before accessing the independently computed prism.
    F.append({})
    b=displacement(minus(C,deriv(lift(B))),23)
    G=[minus(v,deriv(u))for v,u in zip(F,b)]
    A,U=extract(G)
    print('added',len(A),'words',sum(map(len,A)),'letters',size(U),'terms, new generator row',len(G[-1]))
    Q=T+[{a:-m for a,m in deriv(u).items()}for u in U]
    Tp=T+[{}for _ in U]
    assert list(map(deriv,Q))==list(map(deriv,Tp))
    assert not any(apply(R+A,Q,23))
    assert apply(R+A,Tp,23)==list(map(deriv,F))
    print('verified',len(Q),'boundaries',size(Q),'terms, all 23 rows')
    return C,F[:-1],R,T,A,Q
if __name__=='__main__':
    import json
    a=cells(S);r=min(json.load(open('basis.json')),key=len)
    x={a[i]:t for i,t in r}
    generate(lap(x,E),{c:-t for c,t in prism(x,E).items()})
