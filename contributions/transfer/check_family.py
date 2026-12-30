"""Upper bound by one specialization. Lower bound from 32 symbolic lifts.
Verification does not import the primary orbit or elimination code.
"""
from check_inversion import *
from itertools import combinations
def labels(a):
    s=[None,F(0),F(1),F(-1)]
    for v in (2,-a,a+1,2*a+1,a+2,1-a): s.extend([F(v),F(1,v)])
    return s
samples=[labels(i) for i in range(117,126)]
assert all(len(set(s))==16 for s in samples)
ix,cc,dd=system(samples[0][:12],3)
cap=len(ix)-mat(cc+list(dd.values()),len(ix)).rank()
print('Upper bound from specializing at 117:',cap)
assert cap==32
def add(c,k,x):c[k]=c.get(k,0)+x
def boundary(v):
    c={}
    for t,b in v.items():
        for i in range(len(t)):add(c,t[:i]+t[i+1:],(-1)**i*b)
    return {k:x for k,x in c.items() if x}
def check(v):
    total={}
    for t,b in v.items():
        u=[i^1 if i not in (2,3) else i for i in t]
        add(total,tuple(sorted(u)),parity(u)*b)
    assert total=={k:-x for k,x in v.items()}
def match(x,y):
    # Enumerate permutations of y to agree with x. After mapping two
    # finite source points, cross-multiply directly. Each comparison
    # involves at most eight linear denominators, counting repetitions.
    for y1 in permutations(y):
        if any((i==0)!=(j==0) for i,j in zip(x,y1)):continue
        pos=1 if x[0]==0 else 0
        i,j=x[pos:pos+2]; u,v=y1[pos:pos+2]
        if all((s[k]-s[i])*(s[v]-s[u])==(s[l]-s[u])*(s[j]-s[i])
               for s in samples for k,l in zip(x[pos+2:],y1[pos+2:])):
            yield parity(y1)
def affine(v):
    w=v.copy()
    while w:
        x,b=w.popitem()
        if -1 in set(match(x,x)):continue
        for y in list(w):
            eps=next(match(x,y),None)
            if eps is not None:b+=eps*w.pop(y)
        assert not b
C=json.load(open('family_lifts.json'));rows=[]
for item in C.values():
    z=unpack(item['target']); h=unpack(item['primitive'])
    assert all(len(q)==4 and tuple(sorted(set(q)))==q and 0<=min(q)<=max(q)<16 for q in h)
    assert boundary(h)==z and not boundary(z)
    check(h); affine(h)
    rows.append({ix[q]:b for q,b in z.items()})
assert len(rows)==mat(rows,len(ix)).rank()==cap
print('Verified all 32 independent targets and primitives, including symbolic affine cancellations.')
