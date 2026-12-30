"""Exact boundary matrix in the anchored five-cube. The columns are just the
six displayed triangle choices per edge, not every possible admissible triangle."""
from collections import defaultdict,Counter
from itertools import product,combinations
from fractions import Fraction
import json,sys
from encabulator_mcp import linear as L
if not __debug__:raise RuntimeError('Run without -O')
def generate():
    faces=defaultdict(list)
    for i,b in enumerate(product((0,1),repeat=5)):
        V=tuple(2*j+x for j,x in enumerate(b))
        for j in range(5):faces[V[:j]+V[j+1:]].append((i,(-1)**(sum(b)+j)))
    rows={};cols=[];coeff=[];target=Counter();descriptions=[]
    def edge(A,B,s):
        assert A!=B
        key=(min(A,B),max(A,B),s)
        return rows.setdefault(key,len(rows)),(1 if A<B else -1)
    def terms(Q):
        return [(Q[:i]+Q[i+1:],(-1)**i) for i in range(4)]
    def emit(A,B,C,q,k):
        # Record all terms in u_T coordinates in the ambient exterior square.
        # With p=infinity, u_T only uses differences on the three indices T.
        # Never declare u_T admissible on a P edge by itself.
        D=Counter()
        for X,Y,eps in ((A,B,1),(B,C,1),(A,C,-1)):
            for T,v in (terms(q) if len(q)==4 else [(q,1)]):
                r,z=edge(X,Y,T);D[r]+=v*eps*z
        cols.append(dict(D));coeff.append(k);descriptions.append([A,B,C,q])
    for q,((i,c),(j,c1)) in faces.items():
        assert c==-c1
        P,Q,B,D='P'+str(i),'P'+str(j),'B'+str(i),'B'+str(j)
        for t,h in terms(q):
            r,z=edge(P,Q,t);target[r]+=c*h*z
        emit(P,Q,D,q,c);emit(P,B,D,q,-c)
        for t,h in terms(q):emit(B,D,'C'+str(t),t,c*h)
    assert len(cols)==480
    return list(rows),cols,coeff,[target[i] for i in range(len(rows))],descriptions
def run():
    rows,cols,x,b,labels=generate()
    direct=Counter()
    for c,w in zip(cols,x):
        for i,t in c.items():direct[i]+=t*w
    assert [direct[i] for i in range(len(b))]==b
    # For the last missing cone, three oriented coordinates give a shorter dual.
    pv,pw,bv,bw="P30","P31","B30","B31"
    t0=(1,3,5)
    short={rows.index((min(U,V),max(U,V),t0)):(1 if U<V else -1)
           for U,V in [(pv,pw),(pv,bw),(bv,bw)]}
    assert all(not sum(short.get(i,0)*z for i,z in c.items()) for c in cols[:-1])
    assert sum(short.get(i,0)*z for i,z in enumerate(b)) in (1,-1)
    reports=[]
    for keep in (480,479):
        M=dict(rows=len(b),columns=keep,entries=sorted([[i,j,z] for j,c in enumerate(cols[:keep]) for i,z in c.items() if z]))
        rank=L.linear_rank(matrix=M,detail=True)
        ans=L.linear_solve(matrix=M,rhs=b,detail=True)
        assert ans['verified'] and rank['verified']
        cert=ans['certificate']['certificate']
        if keep==480:
            assert ans['verdict']=='solution'
            assert {i:Fraction(u) for i,u in cert['solution']}==dict(enumerate(x))
        else:
            assert ans['verdict']=='inconsistent'
            f=dict((i,Fraction(a)) for i,a in cert['witness'])
            assert all(not sum(f.get(i,0)*z for i,z in c.items()) for c in cols[:keep])
            assert sum(f.get(i,0)*z for i,z in enumerate(b))
        print(len(b),keep,len(M['entries']),rank['rank'],ans['verdict'],len(cert['witness'] or []),file=sys.stderr)
        reports.append(dict(matrix=M,rank=rank,solve=ans))
    print(json.dumps(dict(rows=rows,columns=labels,coefficients=x,rhs=b,three_row_dual=short,cases=reports)))
if __name__=='__main__':run()
