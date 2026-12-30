"""Verify the finite linear algebra for removing the residual at all 15 edges."""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
if not __debug__:raise RuntimeError('Assertions are required')
I=range(6);E=list(combinations(I,2));A=list(combinations(range(5),2))
def edge(i,j):return tuple(sorted((i,j)))
def tree():
    # Tree on the 10 edges of K5, rooted at (0,1).
    for i,j in A:
        if i==0:continue
        yield (i,j),(0,i)
    for i in range(2,5):yield (0,i),(0,1)
def rect(a,b):
    i,=set(a)&set(b)
    j,=set(a)-{i};k,=set(b)-{i}
    return {a:1,b:-1,edge(j,5):-1,edge(k,5):1}
def reduce(v):
    assert all(not sum(v[e] for e in E if i in e) for i in I)
    R=[]
    for a,b in tree():
        m=v[a]
        for e,w in rect(a,b).items():v[e]-=m*w
        R.append(m)
    assert not any(v.values())
    return R
if __name__=='__main__':
    for i,(a,b) in enumerate(tree()):
        R=reduce(Counter(rect(a,b)))
        assert R==[int(k==i) for k in range(9)]
    # For every assignment on the other 9 chords the omitted chord and
    # last five entries are forced by the six star conditions.
    for a in A[1:]:
        v=Counter({a:Q(1),(0,1):Q(-1)})
        for j in range(5):v[j,5]=-sum(v[t] for t in A if j in t)
        reduce(v)
    print('PASS  nine independent rectangles, exact elimination on every star-zero edge basis vector')
