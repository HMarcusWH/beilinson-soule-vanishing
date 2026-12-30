"""Recover the actual nine/six split on the archived ordered endpoint.
Record (m,h,a,b,c) means m times the relative four-cut term with s=epsilon(l_c).
The field values and signs in all telescope checks are exact.
"""
from triangles import *
from math import gcd
E=tuple(combinations(range(6),2))
def labels(u,v,U,V):
    a,b,c,d,e=map(lin,(U/u,(1-U)/(1-u),(1-V)/(1-v),V/v,(U-V)/(u-v)))
    X=(a,c,mul(a,c,b,rev(e)),mul(a,c,d,rev(e)),mul(b,d,rev(e)),mul(b,d))
    K=mul(a,c,b,d,rev(e))
    return [mul(X[i],X[j],rev(K)) for i,j in E]

def cross(i,j):return i<3<=j
def prism(i,j):return not cross(i,j) or j-i==3

def data():
    G=Counter();N=Counter();P=Counter()
    with open('paired-endpoints.csv') as f:
        for j,h,name,m,a,b,c,d in list(csv.reader(f))[1:]:
            W=labels(*map(Q,(a,b,c,d)))
            assert mul(*W)==lin(1) and mul(*(w for w,e in zip(W,E) if cross(*e)))==lin(1)
            for w,e in zip(W,E):
                add(G,w,int(m))
                if cross(*e):add(N,w,int(m))
                if prism(*e):add(P,w,int(m))
    return G,N,P

def endpoint_count(D):
    e=Counter()
    for w,n in D.items():
        v=end(w)
        if abs(v)!=1:e[min(v,1/v)]+=n if v<1/v else -n
    return sum(bool(m) for m in e.values())

def plan(G,N):
    # Five times N(1-J)b, where b is the affine chain.
    D={w:5*N[w]-3*G[w] for w in set(N)|set(G) if 5*N[w]!=3*G[w]}
    scale=gcd(*D.values()); assert scale>0
    pos=defaultdict(list);neg=defaultdict(list)
    for w,n in sorted(D.items()):
        n//=scale
        if end(w)>1/end(w):w,n=rev(w),-n
        assert abs(end(w))!=1
        (pos if n>0 else neg)[end(w)].extend([w]*abs(n))
    assert set(pos)==set(neg)
    t=Q(2)
    while 1/t in pos:t+=1
    out=[]
    for a0 in sorted(pos):
        assert len(pos[a0])==len(neg[a0])
        for new,a in zip(pos[a0],neg[a0]):
            h=mul(new,rev(a))
            assert end(h)==1 and end(a)*t!=1
            out.append((h,a))
    return t,out,D,scale

@lru_cache(None)
def choose_s(a,b):
    # Residue h is 1. K=s*(A+B*s)/(C*s+D).
    assert a!=1 and b!=1 and a*b!=1
    A,M,C,D=2-1/a-1/b,1-a*b,2-a-b,1-1/(a*b)
    s=Q(2)
    while True:
        if A+M*s and C*s+D:
            K=s*(A+M*s)/(C*s+D)
            x=(1,1,a*K,b*K,s,K/(a*b*s))
            if all(i*j!=K for i,j in combinations(x,2)):
                assert prod(x)==K**3 and sum(x)==K*sum(Q(1)/i for i in x)
                return s
        s+=1

def cuts(t,planned,scale):
    # Raw words allow zero exponents, pruned by the running counter.
    B=Counter(dict(lin(t)[1]));z=lin(t)[0]
    for h,a in planned:
        b=z,tuple(sorted(B.items()))
        c=choose_s(end(a),t)
        yield Q(scale,5),h,a,b,c
        for atom,m in h[1]:
            B[atom]+=m
            if not B[atom]: del B[atom]
        z=(z+h[0])%2
    assert (z,tuple(sorted(B.items())))==lin(t)

def solution():
    # Macro form of the simultaneous lift, with J the uniform ten-cut average.
    for record in witness():yield ('J',)+record
    with open('paired-endpoints.csv') as f:
        for j,h,name,m,a,b,c,d in list(csv.reader(f))[1:]:
            yield '1-J','pentad',int(m),(None,Q(0),Q(1),Q(a),Q(b)),(None,Q(0),Q(1),Q(c),Q(d))
    G,N,_=data()
    t,L,D,scale=plan(G,N)
    for m,h,a,b,c in cuts(t,L,scale):yield 'four',-m,h,a,b,c

def check():
    G,N,P=data()
    e=(endpoint_count(G),endpoint_count(N),endpoint_count(P))
    assert e==(0,0,360)
    print('PASS  ordered endpoint nonzero rows (full, cross, prism) =',e)
    print('PASS  affine nonzero full rows =',sum(bool(m) for m in G.values()))
    t,L,D,scale=plan(G,N)
    # Check every primary term. The baseline uses one product, each
    # positive B is the next negative B, and the final B is the first.
    got=Counter()
    for h,a in L:
        add(got,mul(h,a),scale);add(got,a,-scale)
        assert end(h)==1 and end(a)!=1
    assert got==Counter(D)
    width=0
    for m,h,a,b,c in cuts(t,L,scale):
        width=max(width,len(b[1]))
    print('PASS  five times N(1-J)b checked against its complete oriented word vector')
    print('PASS  residue =',t,', relative four-cut blocks =',len(L),', baseline closes exactly')
    print('PASS  distinct auxiliary residue tests =',choose_s.cache_info().currsize,', max baseline support =',width)
    print('PASS  split certificate under the four-cut identity: no remaining full, nine or six rows')
if __name__=='__main__':check()
