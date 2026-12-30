"""Noncentral obstruction. Compute the constraints on 120 independent weights.
The rank lower bounds use reduction mod 1009. Integer identities give the
obstruction itself and the exact rank of the first stack.
"""
from termination import *
def rank(M,prime=1009):
    pivots={}
    for v in M:
        a=list(v)
        for j,c in enumerate(a):
            if c%prime:
                if j not in pivots:
                    q=pow(c,-1,prime)
                    pivots[j]=[q*w%prime for w in a]
                    break
                a[:]=[(b-c*d)%prime for b,d in zip(a,pivots[j])]
    return len(pivots)
def main():
    low=defaultdict(Counter);moved=defaultdict(Counter);fixed=defaultdict(Counter)
    for k,p in enumerate(S):
        assert bt[p]==4*sum(p[i]==i for i in I)-3
        for A in subsets(I,0,2):
            low[A,perm(p,A)][k]+=sign(p)
        for i in I:
            r=omit(p,i)
            block=fixed if p[i]==i else moved
            block[i,min(perm(r,g) for g in V)][k]+=1
    def rows(D):return [[d[j] for j in range(len(S))] for d in D.values()]
    L,M,F=map(rows,(low,moved,fixed))
    B=list(map(bt.get,S))
    assert all(sum(a*b for a,b in zip(row,B))==0 for row in L+M)
    assert all(sum(a*b for a,b in zip(row,B))==20 for row in F)
    ranks=[rank(v) for v in (L,L+M,L+M+F)]
    assert ranks==[78,119,120]
    print("PASS  ranks mod 1009 for low, low+moved, low+moved+fixed =",*ranks)
    print("PASS  rational ranks of the two larger systems = 119 and 120 by integer null vector and column count")
    # Linear identity for arbitrary weights. Compare on every coordinate vector.
    # sum(all fibers at i) - sum(fixed at all i)/3, minus the signed versions.
    # The RHS has no transposition or even coordinates.
    for k,p in enumerate(S):
        f=sum(row[k] for row in F)
        tot=sum(r[k] for r in F+M) # 5
        a=low[(),()][k]
        b=sum(low[(i,),(i,)][k] for i in I)
        lhs=3*tot-5*f-5*(3*a-b)
        rhs={types[5]:20,types[4]:30}.get(cyc(p),0)
        assert lhs==rhs
    print("PASS  dual obstruction on 120 basis vectors, required value =",20*30-30*60)
if __name__=='__main__':main()
