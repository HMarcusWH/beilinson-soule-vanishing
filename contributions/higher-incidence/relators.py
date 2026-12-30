"""Recover relation words from transported, signed triple occurrences."""
from loop import *

def find_moves(C,repeat=2):
    # Explicit fixture has 2 occurrences for each face shape. Four
    # permutations may induce the same projective shape of a generic face.
    incid=defaultdict(list)
    for t,m in C.items():
        for i in range(len(t)):
            u=omit(t,i)
            incid[project_key(u)[0]].append((u,m*(-1)**i))
    counts=Counter()
    for r in incid.values():
        assert len(r)==2
        (u,m),(v,n)=r
        if u==v and m==-n: continue
        for perm in permutations(range(4)):
            if m!=-n*sign(perm):continue
            w=tuple(v[i] for i in perm)
            if cr(w)!=cr(u):continue
            g=transport(u,w)
            counts[min(g,inv(g))]+=1
    return sorted(g for g,n in counts.items() if n>=repeat),counts

def shift(gens,t,letter):
    h=gens[abs(letter)-1]
    return apply(h if letter>0 else inv(h),t)
def canonical(gens,t,letters):
    z=t;opts=[]
    for s,w in [(1,tuple(letters)),(-1,tuple(-a for a in reversed(letters)))]:
        for i,b in enumerate(w):
            opts.append((w[i:]+w[:i],s,z))
            z=shift(gens,z,b)
        assert z==t
    return min(opts,key=lambda x:x[0])
def recover(G,F):
    return recover_flow(G,boundary(F))

def recover_flow(G,T):
    # Pass to ordered tuples to avoid quotient stabilizers. Each arc carries
    # a positive mass. Reverse the direction of a negative occurrence.
    assert not delta(G,T)
    flow=defaultdict(Counter)
    for i,Y in enumerate(T,1):
        for t,m in Y.items():
            assert len(t) in (3,4) and type(m) in (Q,int)
            for u in permutations(t):
                n=Q(m,factorial(len(t)))*sign(tuple(t.index(x) for x in u))
                v=shift(G,u,i)
                if n>0:flow[u][i]+=n
                else:flow[v][-i]-=n
    initial=sum(len(z) for z in flow.values());count=0
    pieces=defaultdict(list)
    while flow:
        z=next(iter(flow));visited={};walk=[]
        while z not in visited:
            assert z in flow,'unbalanced triple arcs'
            visited[z]=len(walk)
            b=min(flow[z]);walk.append((z,b));z=shift(G,z,b)
        cycle=walk[visited[z]:]
        a=min(flow[u][b] for u,b in cycle)
        for u,b in cycle:
            flow[u][b]-=a
            if not flow[u][b]:del flow[u][b]
            if not flow[u]:del flow[u]
        word,s,t=canonical(G,z,[b for _,b in cycle])
        pieces[word].append((s*a,t));count+=1
    R=sorted(pieces);A=[chain(pieces[w]) for w in R]
    assert operator(fox(G,R),A)==T
    return R,A,initial,count
