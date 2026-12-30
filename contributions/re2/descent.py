"""Four simultaneous replacements in labeled 4-chains.
Free product of two diagonal label groups. Equality in the free product suffices
for the indicated face pairings. New fixed points are formal orbit names.
This tests signed chain identities, not rational field membership or K-theory.
"""
from functools import lru_cache
from collections import Counter
import json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import anchor as a
if not __debug__: raise RuntimeError('Run without -O')
@lru_cache(None)
def mul(g,h):
    stack=list(g)
    for k,v in h:
        if stack and stack[-1][0]==k:
            _,u=stack.pop();v=tuple(i+j for i,j in zip(u,v))
        if any(v):stack.append((k,v))
    return tuple(stack)
@lru_cache(None)
def inv(g):
    return tuple((k,tuple(-i for i in v)) for k,v in g[::-1])
def rep(k,v):return ((k,v),) if any(v) else ()
def omit(w,i):return w[:i]+w[i+1:]
def nonzero(c):return {w:n for w,n in c.items() if n}
def run(model):
    points=[];index={}
    def point(v,g):
        t=(v,g)
        if t not in index:index[t]=len(points);points.append(t)
        return index[t]
    @lru_cache(None)
    def act(g,x):
        v,h=points[x];return point(v,mul(g,h))
    def norm(w,nvar):
        g=inv(points[w[-nvar if nvar else 0]][1])
        if not g:return w
        return tuple(act(g,x) for x in w)
    def boundary(c,nvar):
        cnt=Counter()
        for w,t in c.items():
            for i in range(len(w)):
                k=nvar-int(i>=len(w)-nvar)
                cnt[norm(omit(w,i),k)]+=(-1)**i*t
        return nonzero(cnt)
    base=list(a.cube() if model=='cube' else a.torus())
    F=base[0][0]
    z=Counter()
    for side in ([1,2] if model=='cut' else [1]):
        for i,(V,L,s) in enumerate(base):
            if model=='cut' and not i:continue
            u=tuple(point(('var',0 if v in F else side,v),rep(side,h)) for v,h in zip(V,L))
            z[norm(u,5)]+=s*(-1)**(side-1)
    z=nonzero(z)
    assert not boundary(z,5)
    stages=[]
    for nvar in (5,4,3,2):
        cones=Counter();new=Counter()
        for w,c in z.items():
            assert len(w)==5 and w==norm(w,nvar)
            key=w[-nvar:]
            p=point(('anchor',nvar,key),())
            assert p not in w
            cones[p,*w]+=c
            for i in range(5-nvar,5):
                new[norm((p,)+omit(w,i),nvar-1)]+=(-1)**i*c
        # The boundary of the six-lists must equal the old minus the new chain.
        d=boundary(cones,nvar)
        new=nonzero(new)
        assert len(d)==len(z)+len(new) and all(d[w]==c for w,c in z.items()) and all(d[w]==-c for w,c in new.items())
        assert not boundary(new,nvar-1)
        stages.append(dict(variables=nvar,old=len(z),six_lists=len(cones),new=len(new),
                abs_norm=sum(abs(c) for c in new.values()),new_boundary=0,comparison=True))
        z=new
    act.cache_clear()
    return dict(model=model,stages=stages)
if __name__=='__main__':print(json.dumps([run(s) for s in ('cube','torus','cut')],indent=2))
