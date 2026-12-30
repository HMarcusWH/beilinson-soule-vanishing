"""Determine the full affine-orbit relation over Q(a) by polynomial identity.
Nine distinct regular evaluations separate numerator polynomials of degree at most eight.
"""
import inversion as inv
from inversion import F, permutations, sign, rank, inf, key
from functools import lru_cache
import json

def labels(a):
    t=2*a+1
    return [inf,F(0),F(1),F(-1),F(2),F(1,2),-a,-1/a,a+1,1/(a+1),t,1/t]
table=[labels(F(n)) for n in range(101,110)]
assert all(len(set(p))==len(p) for p in table)
@lru_cache(None)
def orbit(q):
    imgs={}
    for i,j in permutations([x for x in q if x],2):
        tags=[]
        for p in table:
            u=[key(inf if not x else (p[x]-p[i])/(p[j]-p[i])) for x in q]
            tags.append(u)
        # sort by first specialization only, then keep the same slots at all nine.
        vs=list(zip(*tags)); tag=tuple(sorted(vs)); eps=sign(vs)
        if tag in imgs and imgs[tag]!=eps:return {}
        imgs[tag]=eps
    u=min(imgs); return {u:imgs[u]}
def evaluate(extra=()):
    orbit.cache_clear()
    for a,p in zip(map(F,range(101,110)),table):
        del p[12:]
        for f in extra:
            x=f(a)
            if x==0: raise ValueError()
            p.extend([x,1/x])
        if len(set(p))!=len(p): raise ValueError()
    idx={x:i for i,x in enumerate(table[0])}
    inv.aff=lambda t: orbit(tuple(idx[x] for x in t))
    return inv.compute(table[0])
if __name__=='__main__':
    new,v,_=evaluate()
    old,u,_=inv.compute(table[0][:10])
    z={tuple(x['indices']):int(x['coefficient']) for x in json.load(open('inversion.json'))['target']}
    assert rank(old+[z])==len(old) and rank(u+[z])==rank(u)+1 and rank(v+[z])==rank(v)
    print('Generic base: target, image, gap',len(old),rank(u),len(old)-rank(u))
    print('Generic extension: target, image, gap',len(new),rank(v),len(new)-rank(v))
    print('Old gap remaining',rank(v+old)-rank(v))
    # Add two more reciprocal pairs. Every coordinate is a ratio of linear
    # polynomials. Normalizing at two slots has numerator/denominator degree
    # at most four. Equality at nine regular values is a polynomial identity.
    plus=lambda a:a+2
    minus=lambda a:1-a
    for extra in [[plus],[minus],[plus,minus]]:
        targets,cols,lifts=evaluate(extra)
        res=rank(cols+new)-rank(cols)
        print('Length, target, image, old 12-point residual',len(table[0]),len(targets),rank(cols),res)
        assert res==2-len(extra)
    assert (len(targets),rank(cols))==(84,74)
    n=len(cols)
    _,kernel=inv.reduce_cols(cols+new,True)
    cert={}
    for rel in kernel:
        k=max(rel)
        if k<n: continue
        scalar=rel.pop(k)
        assert all(j<n for j in rel)
        lift=inv.lin(lifts,{j:F(-x,scalar) for j,x in rel.items()})
        inv.primal_check(table[0],lift,new[k-n])
        cert[k-n]={'target':inv.show(new[k-n]),'primitive':inv.show(lift)}
    assert sorted(cert)==list(range(32))
    with open('family_lifts.json','w') as f:json.dump(cert,f,sort_keys=True)
    print('Supplied lifts for all',len(cert),'basis vectors of the 12-label target.')
