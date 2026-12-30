"""One-vertex quaternion cubes, as in Rungtanapirom–Stix–Vdovina (arXiv:1808.03290, §2).
Letters are a+bi in F_7[i] with i^2=-1, encoded by a+7b. Group acts on the left.
"""
from functools import cache
from itertools import product,combinations
from collections import Counter,deque
from math import prod
if not __debug__:raise RuntimeError('Assertions required')
def el(x,y):return x%7+7*(y%7)
def norm(a):return ((a%7)**2+(a//7)**2)%7
def mul(a,b):
    x,y=a%7,a//7;v,w=b%7,b//7
    return el(x*v-y*w,x*w+y*v)
def add(a,b):return el(a%7+b%7,a//7+b//7)
def neg(a):return el(-(a%7),-(a//7))
def bar(a):return el(a%7,-(a//7))
def inv(a):return mul(bar(a),pow(norm(a),-1,7))
@cache
def across(a,b):
    # g_a^-1 g_b = g_{b'} g_{a'} projectively. b' is seen across the a-edge.
    assert norm(a)!=norm(b)
    v=add(neg(a),b)
    return mul(bar(b),mul(v,inv(bar(v))))
colors=range(1,7)
L={i:tuple(a for a in range(1,49) if norm(a)==i) for i in colors}
def shift(c,d):return tuple(across(d,b) for b in c)
def flip(c,i):return tuple(neg(a) if j==i else across(c[i],a) for j,a in enumerate(c))
def omit(c,i):return c[:i]+c[i+1:]
def advance(c,idx):
    for i in idx:c=flip(c,i)
    return c
@cache
def canonical(c):
    if c in table:return table[c]
    o={c:1}
    for i in range(len(c)):
        more={flip(b,i):-v for b,v in o.items()}
        assert not more.keys()&o.keys()
        o.update(more)
    a=min(o)
    for b,s in o.items():table[b]=(a,s*o[a])
    return table[c]
table={}
def allmarked(S):return product(*(L[i] for i in S))
def cells(S):
    return [c for c in allmarked(S) if canonical(c)[0]==c]
def sparse(d):return {a:m for a,m in d.items() if m}
def emit(out,c,m):
    r,t=canonical(c);out[r]+=t*m
def boundary(x):
    out=Counter()
    for c,m in x.items():
        for i in range(len(c)):
            b=omit(c,i);t=(-1)**i*m
            emit(out,b,-t);emit(out,shift(b,c[i]),t)
    return sparse(out)
def prism(x,E):
    out=Counter()
    for c,m in x.items():
        for d in E:emit(out,c+(d,),m)
    return sparse(out)
def lap(x,E):
    out=Counter()
    for c,m in x.items():
        emit(out,c,len(E)*m)
        for d in E:emit(out,shift(c,d),-m)
    return sparse(out)
def reach(S,E):
    first=next(allmarked(S))
    paths={first:()};q=deque([first])
    while q:
        c=q.popleft()
        for d in E:
            b=shift(c,d)
            if b not in paths:
                paths[b]=paths[c]+(d,);q.append(b)
    return paths
if __name__=='__main__':
    for S in combinations(range(1,6),4):
        t,=set(range(1,6))-set(S)
        p=reach(S,L[t]);print(S,len(cells(S)),len(p),max(map(len,p.values())))
