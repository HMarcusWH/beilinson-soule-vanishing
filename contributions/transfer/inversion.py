"""Finite rational tests of the common-boundary criterion. Use the actual
affine group of Q on the projective line, with a finite menu of subsets.
"""
from fractions import Fraction as F
from replay import *
inf='oo'
def key(t):
    return (t==inf,F(0) if t==inf else t)
def inv(x):
    return F(0) if x==inf else inf if x==0 else 1/x
def aff(q):
    # All orderings and every affine identification, including odd stabilizers.
    out={}
    for i,j in permutations([k for k,x in enumerate(q) if x!=inf],2):
        a,b=q[i],q[j]
        vals=tuple(key(x if x==inf else (x-a)/(b-a)) for x in q)
        tag=tuple(sorted(vals)); eps=sign(vals)
        if tag in out and out[tag]!=eps:return {}
        out[tag]=eps
    u=min(out)
    return {u:out[u]}
def compute(P):
    ix={x:i for i,x in enumerate(P)}
    def sm(q): return tuple(ix[inv(P[x])] for x in q)
    def orbit(q): return aff([P[i] for i in q])
    def minus(k):
        cols=[]
        for t in combinations(range(len(P)),k):
            u=sm(t)
            c=Counter({t:1});term(c,u,-1); c=clean(c)
            if c and min(c)==t: cols.append(c)
        return cols
    def both(k):
        mi=minus(k); q={t:orbit(t) for t in combinations(range(len(P)),k)}
        _,rels=reduce_cols([lin(q,v) for v in mi],True)
        return [lin(mi,a) for a in rels]
    # Triangles must be actual cycles. Four-lists must be in both subspaces.
    tri=both(3); four=both(4)
    _,zz=reduce_cols([bd(c) for c in tri],True)
    targets=[lin(tri,z) for z in zz]; lifts=[bd(c) for c in four]
    r=rank(lifts); assert rank(lifts+targets)==len(targets)
    return targets,lifts,four
def points(v):
    P=[inf,F(0)]
    for y in v:
        x=F(y)
        for a in (x,inv(x)):
            if a not in P:P.append(a)
    return P
def solve(cols,z):
    r,ker=reduce_cols(cols+[z],True)
    rel=next((v for v in ker if v.get(len(cols))),None)
    if rel is None: return
    m=rel.pop(len(cols))
    return {i:F(-v,m) for i,v in rel.items()}
def primal_check(P,t,z):
    ix={x:i for i,x in enumerate(P)}
    rows=Counter(); anti=Counter(t)
    for q,v in t.items():
        accum(rows,aff([P[i] for i in q]),v)
        term(anti,tuple(ix[inv(P[x])] for x in q),v)
    assert not clean(rows) and not clean(anti) and bd(t)==z
def show(z):
    return [{'indices':list(k),'coefficient':str(v)} for k,v in sorted(z.items())]
def run():
    base=[1,-1,2,-2,3]
    p=points(base); a,b,c=compute(p)
    assert (len(a),rank(b))==(31,30)
    z=min((x for x in a if rank(b+[x])>30),key=len)
    assert not bd(z)
    # Dual certificate for the exact menu, normalized to evaluation one.
    rows=sorted(set(z).union(*b))
    coeff=solve([{j:v[r] for j,v in enumerate(b+[z]) if r in v} for r in rows],{len(b):1})
    f={rows[i]:v for i,v in coeff.items()}
    def ev(d): return sum(f.get(k,0)*v for k,v in d.items())
    assert ev(z)==1 and all(ev(x)==0 for x in b)
    report=dict(points=list(map(str,p)),target=show(z),original_separator=show(f),
                base_target_dimension=len(a),base_image_rank=rank(b),extensions={})
    for x in [-3,4,5,-5,'5/2','-5/2','3/2',6]:
        p1=points(base+[x]); assert p1[:len(p)]==p
        targets,v,c=compute(p1); r=rank(v)
        lost=rank(v+a)-r
        data=dict(points=list(map(str,p1)),new_target_dimension=len(targets),
                  new_image_rank=r,old_gap_remaining=lost)
        if lost==0:
            sol=solve(v,z); t=lin(c,sol); primal_check(p1,t,z)
            data.update(lift=show(t),lift_support=len(t))
        else: assert rank(v+[z])==r+1
        report['extensions'][str(x)]=data
    assert report['extensions']['5']['old_gap_remaining']==0
    assert report['extensions']['-3']['old_gap_remaining']==1
    return report
if __name__=='__main__':
    out=run()
    with open('inversion.json','w') as f: json.dump(out,f,indent=2)
    print(out['points'],len(out['target']),len(out['original_separator']))
    for x,d in out['extensions'].items():
        print(x,d['new_target_dimension'],d['new_image_rank'],d['old_gap_remaining'],d.get('lift_support'))
