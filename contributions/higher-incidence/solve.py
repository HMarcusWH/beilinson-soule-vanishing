"""Derive corrections from pentads only. No solution or filling reader."""
from stress import adversarial
from relators import recover, recover_flow, find_moves
from loop import *
from files import read
import json

def add(a,b):return lin((1,a),(1,b))
def scale(n,a):return lin((n,a))
def encode(v):
    return [[str(n)]+['inf' if x is None else str(x) for x in t] for t,n in v.items()]
def solve(C,verbose=True,offset=0):
    G,F=adversarial(C,offset)
    R,T,_,_=recover(G,F)
    D=fox(G,R)
    W=boundary(T)
    assert operator(D,T)==boundary(F) and not any(operator(D,W))
    q0,err=support_rule(D,T)
    log=print if verbose else (lambda *a:None)
    log('original',len(C),'pentads',len(G),'rows',len(R),'words. Support rule leaves',sum(map(len,err)),'terms.')
    H,c=find_moves(C)
    roots={}
    literal=[]
    for i,(g,f) in enumerate(zip(G,F)):
        y=move(g,f)
        if y==f:
            literal.append(i);continue
        L=[b for h in H for b in (h,inv(h)) if move(b,f)==y]
        assert len(L)==1
        roots[i]=G.index(L[0])
    core=sorted(set(roots.values()))
    assert all(roots[u]==u for u in core)
    nonroot=sorted(set(roots)-set(core))
    K={i:mul(inv(G[u]),G[i]) for i,u in roots.items()}
    assert all(move(K[i],F[i])==F[i] and mul(K[i],K[i])==unit for i in roots)
    log('zero-based core rows',core,'multiplicities',dict(Counter(roots.values())))
    V=[{} for _ in R]
    literal_extra=[];literal_closed=[]
    for i in literal:
        assert mul(G[i],G[i])==unit
        w=(-i-1,-i-1)
        v=scale(Q(-1,2),d(F[i]))
        if w in R:V[R.index(w)]=v
        else:literal_extra.append(w);literal_closed.append(v)
    log('additional isolated involutions',len(literal_extra))
    # Each eligible old word has image in the fixed subspace of
    # every nonroot row stabilizer. No commutativity is used.
    A={i:{} for i in nonroot}
    bad={j for i in literal for j,h in D[i] if len(R[j])!=2 or len(set(R[j]))!=1}
    for i in nonroot:
        for (j,h),m in D[i].items():
            if m!=D[i].get((j,mul(K[i],h)),0):bad.add(j)
            A[i].setdefault(j,[]).append((m,h))
    J=set().union(*(set(row) for row in A.values()))-bad
    E=vdiff(boundary(F),operator(fox(G,R+literal_extra),V+literal_closed))
    assert not any(E[i] for i in literal)
    pivots=[]
    while J:
        cand=[]
        for i,row in A.items():
            js=set(row)&J
            if len(js)!=1:continue
            j,=js
            if len(row[j])==1+(K[i]!=unit):cand.append((i,j))
        if not cand:break
        i,j=min(cand)
        assert not d(E[i]) and move(K[i],E[i])==E[i]
        (m,h)=A[i][j][0]
        V[j]=scale(Q(1,m*len(A[i][j])),move(inv(h),E[i]))
        for l,row in enumerate(D):
            correction=lin(*[(n,move(g,V[j]))for (s,g),n in row.items()if s==j])
            E[l]=diff(E[l],correction)
        assert not E[i]
        J.remove(j);pivots.append((i,j))
    log('ineligible old words',sorted(bad)[:12],'pivots',len(pivots),'unused eligible',len(J))
    assert all(not E[i] for i,j in pivots)
    extra=literal_extra.copy();Z=literal_closed.copy()
    for i in nonroot:
        if not E[i]:continue
        u=roots[i];n=1+(K[i]!=unit)
        assert not d(E[i]) and move(K[i],E[i])==E[i]
        extra.append((i+1,-u-1)*n)
        Z.append(scale(Q(1,n),E[i]))
        E[u]=add(E[u],E[i]);E[i]={}
    log('bridge relations',len(extra)-len(literal_extra),dict(Counter(map(len,extra[len(literal_extra):]))))
    assert E==vdiff(boundary(F),operator(fox(G,R+extra),V+Z))
    assert not delta(G,E) and not any(boundary(E))
    assert all(not v or i in core for i,v in enumerate(E))
    log('core residual sizes',list(len(E[i]) for i in core))
    # Extract the last relations directly from the four remaining rows.
    B,S,_,_=recover_flow(G,E)
    q,res=support_rule(fox(G,B),S)
    log('core words',len(B),'lengths',list(map(len,B))[:30],'boundary sizes',list(map(len,boundary(S)))[:30],'errors',sum(map(len,res)))
    assert not any(res)
    extra+=B;Z+=vdiff(S,q)
    DP=fox(G,R+extra); TP=T+[{} for w in extra]
    assert all({p:n for p,n in row.items() if p[0]<len(R)}==old for old,row in zip(D,DP))
    assert not any(boundary(V+Z)) and operator(DP,V+Z)==boundary(F)
    Qlift=vdiff(TP,V+Z)
    assert boundary(Qlift)==boundary(TP) and not any(operator(DP,Qlift))
    log('PASS all',len(DP),'row equations and',len(Qlift),'edge equations. Extra words',len(extra))
    return dict(words=extra,correction=list(map(encode,Qlift)),pivots=pivots,core=core)
if __name__=='__main__':
    data=solve(read('pentads.csv'))
    with open('solution.json','w') as f:json.dump(data,f,separators=(',',':'))
