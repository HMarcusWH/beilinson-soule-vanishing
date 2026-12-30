"""Fix every row of the less favorable 480-move choice by appending relations.
The supplied successful witness is an input to this conversion.
"""
from loop import *
from relators import recover,recover_flow
from files import read
from stress import adversarial
import json

def extend():
    C=read('pentads.csv')
    g,f=adversarial(C)
    R,T,_,_=recover(g,f)
    D=fox(g,R)
    q0,err=support_rule(D,T)
    assert sum(map(len,err))==384
    print('Starting with',len(g),'generators,',len(R),'words,',sum(map(len,err)),'unresolved entries')
    data=json.load(open('moves.json'))
    h=[mat(*map(Q,M)) for M in data['generators']]
    B=[{tuple(map(Q,t)):Q(m) for m,*t in b} for b in data['transport']]
    G=g+h
    F=f+[{} for _ in h]
    K=f+[lin((-1,d(b))) for b in B]
    assert not delta(G,K) and boundary(F)==boundary(K)
    words,S,n,k=recover_flow(G,K)
    print('Four-tuple step used',n,'ordered arcs and',k,'circuits, grouped into',len(words),'additional words')
    D1=fox(G,R+words)
    assert D1[:len(g)]!=D
    assert all({p:c for p,c in row.items() if p[0]<len(R)}==old for old,row in zip(D+[{} for _ in h],D1))
    T1=T+[{} for _ in words]
    q1=q0+[{} for _ in words]
    assert operator(D1,T1)==boundary(F)
    assert operator(D1,q1)==err+[{} for _ in h]
    V=[cone(Q(2179),w) for w in vdiff(T,q0)]+[lin((-1,s)) for s in S]
    dV=boundary(V)
    assert operator(D1,dV)==[lin((-1,w)) for w in err]+[{} for _ in h]
    q=vdiff(q1,[lin((-1,w)) for w in dV])
    assert boundary(q)==boundary(T1) and not any(operator(D1,q))
    print('PASS  all original columns preserved, all',len(D1),'rows zero, all required edge boundaries preserved')
    L,B=assemble(C,G,F,D1,T1,q,Q(2179),Q(3943))
    assert not d(diff(C,delta(G,B)))
    print('PASS  assembled actual equality using',len(L),'six-point terms and',sum(map(len,B)),'transported pentad terms')
if __name__=='__main__':extend()
