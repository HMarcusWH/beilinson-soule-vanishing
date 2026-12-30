"""Recover the filling from pentads.csv alone. No fixture import."""
from loop import *
from relators import recover,find_moves
from scan import glue
from files import read,save
from stress import adversarial
import json
def solve(C):
    assert all(generic(t) for t in C)
    G,hist=find_moves(C)
    F,parts,stats,opts=glue(C,G)
    assert len(parts)==1 and parts[0][2] is None
    h=parts[0][-1]
    assert mat(1,3,0,1) in h and any(g[2]!=0 for g in h)
    print('PASS  found',len(G),'repeated moves, face pair counts',sorted(stats.items()))
    print('PASS  one component,',len(h-{unit}),'distinct nonidentity based loop maps, translation and moving infinity')
    R,T,n,k=recover(G,F)
    D=fox(G,R);q,res=support_rule(D,T)
    assert not any(res) and all(len(row)<=2 for row in D)
    print('PASS  ordered triple arcs',n,', circuits',k,', recovered words',R)
    print('PASS  quadruple boundaries',list(map(len,boundary(F))),', transported triangle edge counts',list(map(len,boundary(T))))
    L,B=assemble(C,G,F,D,T,q,Q(2179),Q(3943))
    assert all(generic(t) for t in L) and all(generic(t) for b in B for t in b)
    assert project(d(L))==project(C)
    print('PASS  full actual chain identity,',len(C),'input pentads,',len(L),'six-point terms,',sum(map(len,B)),'transported pentad terms')
    save('filling.csv',L)
    with open('moves.json','w') as f:
        json.dump({'generators':[list(map(str,g)) for g in G],'relations':R,'transport':[ [[str(m)]+list(map(str,t)) for t,m in b.items()] for b in B]},f,indent=1)
    return L
def probes(C):
    from gluing import X
    for A in [d(single(*X)),C]:
        G,F=adversarial(A)
        R,T,n,k=recover(G,F)
        D=fox(G,R);q,res=support_rule(D,T)
        cnt=Counter(map(len,D))
        print('Stress',len(A),'pentads, row lengths',sorted(cnt.items()),'nonclosed triangle coefficients',sum(bool(d(t)) for t in T),'remaining triangle entries',sum(map(len,res)))
        if len(A)==6:
            assert all(len(row)<=2 for row in D) and any(boundary(T)) and not any(res)
            L,B=assemble(A,G,F,D,T,q,Q(2179),Q(3943))
            assert project(d(L))==project(A)
            print('PASS  nonzero edge defect corrected by averaging on its own support')
        else:
            assert cnt=={2:384,4:96} and sum(map(len,res))==384
            assert all(len(row)==4 for row,t in zip(D,res) if t)
            print('PASS  alternate choices fail the support average, all failed rows have four terms')
if __name__=='__main__':
    C=read('pentads.csv');solve(C);probes(C)
