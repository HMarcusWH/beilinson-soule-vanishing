"""One-parameter family. Verify ordered affine maps over Q(a), not by sampling."""
import json
from sympy import symbols, cancel, Rational
from replay import sign, term, clean, bd, Counter
from check_inversion import unpack
a=symbols('a'); b=a+1; t=2*a+1
P=[None,0,1,-1,2,Rational(1,2),-a,-1/a,b,1/b,t,1/t]
rec=[1,0,2,3,5,4,7,6,9,8,11,10]
assert all(cancel(P[i]*P[rec[i]]-1)==0 for i in range(2,12))
data=json.load(open('inversion.json'))
ex=data['extensions']['5']
assert all(cancel((P[i]+0*a).subs(a,2)-Rational(ex['points'][i]))==0 for i in range(1,12))
T=unpack(ex['lift']); Q=list(T); z=unpack(data['target'])
assert bd(T)==z and not bd(z) and max(max(k) for k in z)<10
v=Counter(T)
for q,c in T.items(): term(v,tuple(rec[i] for i in q),c)
assert not clean(v)
# (source index, partner index, permutation of partner positions)
maps=[(0,0,(0,1,3,2)),(1,2,(0,1,3,2)),(3,4,(0,1,3,2)),(5,6,(0,1,3,2)),
      (7,8,(0,1,3,2)),(9,12,(0,3,2,1)),(10,11,(0,2,3,1)),
      (13,15,(2,0,1,3)),(14,16,(1,2,3,0))]
assert set(range(17))=={k for i,j,_ in maps for k in [i,j]}
for i,j,perm in maps:
    x=[P[u] for u in Q[i]]; y=[P[Q[j][k]] for k in perm]
    assert [w is None for w in x]==[w is None for w in y]
    x,y=([w+0*a for w in z if w is not None] for z in (x,y))
    m=cancel((y[1]-y[0])/(x[1]-x[0])); c=cancel(y[0]-m*x[0])
    assert m!=0 and all(cancel(m*u+c-v)==0 for u,v in zip(x,y))
    assert T[Q[i]]*sign(perm)+T[Q[j]]==0
    print(i,j,perm,'slope',m,'offset',c)
print('Verified symbolic affine cancellation, anti-invariance, boundary and specialization.')
