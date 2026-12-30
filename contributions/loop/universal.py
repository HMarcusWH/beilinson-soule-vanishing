"""Universal alternating endpoint sums over signed formal bracket monomials.
A monomial consists of one sign and exponents on the ten brackets [ij].
No field evaluation, factorization, numerical hashing or polynomial reduction.
"""
from itertools import permutations,combinations
from collections import Counter
I=tuple(range(5))
edges=tuple(combinations(I,2))
one=(0,)+(0,)*10
def bracket(i,j):
    assert i!=j
    return (int(i>j),)+tuple(int(e==tuple(sorted((i,j)))) for e in edges)
def mul(*W):
    s,*e=map(sum,zip(*W))
    return (s%2,*e)
def inv(w):return (w[0],)+tuple(-m for m in w[1:])
def minus(w):return (1-w[0],*w[1:])
def div(w,b):return mul(w,inv(b))
def sign(h):return (-1)**sum(x>y for x,y in combinations(h,2))
def cross(a,b,c,d):
    return div(mul(bracket(d,b),bracket(c,a)),mul(bracket(d,a),bracket(c,b)))
def coords(h):
    a,b,c,d,e=h
    u=cross(a,b,c,d);v=cross(a,b,c,e)
    # 1-u, 1-v via interchange of normalized zero and one.
    U=cross(a,c,b,d);V=cross(a,c,b,e)
    # u-v = (c-a)(b-a)(d-e)/((c-b)(d-a)(e-a))
    w=div(mul(bracket(c,a),bracket(b,a),bracket(d,e)),mul(bracket(c,b),bracket(d,a),bracket(e,a)))
    return u,U,V,v,w
def push(C,w,n):
    if w==inv(w):return
    if w<inv(w):C[w]+=n
    else:C[inv(w)]-=n
def formal():
    G,N,P=Counter(),Counter(),Counter()
    E={e:Counter() for e in combinations(range(6),2)}
    for h in permutations(I):
        x=coords(h)
        for k,r in [((0,2,3,4,1),1),((1,2,0,4,3),-2)]:
            y=coords(tuple(h[i] for i in k))
            a,b,c,d,g=(div(t,s) for s,t in zip(x,y))
            X=(a,c,div(mul(a,c,b),g),div(mul(a,c,d),g),div(mul(b,d),g),mul(b,d))
            K=div(mul(a,c,b,d),g)
            for i,j in combinations(range(6),2):
                w=div(mul(X[i],X[j]),K)
                assert w!=one
                push(G,w,r*sign(h))
                push(E[i,j],w,r*sign(h))
                if i<3<=j:push(N,w,r*sign(h))
                if not i<3<=j or j-i==3:push(P,w,r*sign(h))
    return E,tuple(Counter({k:n for k,n in M.items() if n}) for M in (G,N,P))
def basis():
    B=[Counter() for _ in range(3)]
    for i in I:
        a,b,c,d=I[:i]+I[i+1:]
        u=cross(a,b,c,d);v=cross(a,c,b,d)
        for w in (u,minus(div(v,u)),inv(v)):
            for M,z in zip(B,(w,minus(w),mul(w,w))):push(M,z,(-1)**i)
    return B
directions=(0,1,-1,-1,1,-1,1,-1,1,0,1,-1,1,-1,0)
def audit():
    E,(G,N,P)=formal();B=basis()
    D=Counter({w:n for w,n in E[0,2].items() if n and all(not b[w] for b in B)})
    assert len(D)==60 and set(map(abs,D.values()))=={2}
    assert [len(b) for b in B]==[15]*3
    keys=set().union(*(set(x) for x in B+[D]))
    assert len(keys)==105
    def equal(M,r):
        return all(M[w]==sum(b[w]*z for b,z in zip(B+[D],r)) for w in set(M)|keys)
    for (i,j),k in zip(E,directions):
        y=(16 if k>=0 else 0,-8 if i in (2,4) and j==i+1 else 0,8 if (i,j)==(0,1) else 0,k)
        assert equal(E[i,j],y)
    assert equal(G,[144,-16,8,0]) and equal(N,[80,-8,0,0])
    assert not equal(P,[64,-8,8,0])
    print('PASS  3600 individual formal bracket words, 15 edge identities, 45 face symbols and 60 further symbols')
    adj=list(E);counts=Counter()
    for c in combinations(range(15),9):
        deg=Counter(i for j in c for i in adj[j])
        if len(deg)!=6 or set(deg.values())!={3}:continue
        selected={adj[i] for i in c}
        has_tri=any(set(combinations(t,2))<=selected for t in combinations(range(6),3))
        counts[has_tri,sum(directions[j] for j in c)==0]+=1
    assert counts=={(True,True):12,(True,False):48,(False,True):4,(False,False):6}
    assert all(sum(k for e,k in zip(E,directions) if i in e)==0 for i in range(6))
    print('PASS  4 of 10 cuts and 12 of 60 triangular prisms annihilate the signed direction')
if __name__=='__main__':audit()
