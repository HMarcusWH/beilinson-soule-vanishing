"""Independently verify alternate repairs and reject five modifications."""
from check56 import *
from copy import deepcopy
def check_file(name):
    x=load(name)
    G=[red(*map(Q,t)) for t in x['G']]
    F=list(map(decode,x['F']));C=decode(x['C'])
    T=list(map(decode,x['T']));V=list(map(decode,x['Q']))
    D=[fox(G,w) for w in x['R']]
    assert delta(G,F)==boundary(C)
    assert apply(D,T,len(G))==list(map(boundary,F))
    assert list(map(boundary,T))==list(map(boundary,V))
    assert not any(apply(D,V,len(G)))
    L=decode(x['L']);B=list(map(decode,x['B']))
    assert C==lin((1,boundary(L)),(1,delta(G,B)))
    n=x['previous'];A=[Counter() for g in G];counts=Counter()
    for j,col in enumerate(D[:n]):
        for (i,g),m in col.items():A[i][j]+=m;counts[i]+=1
    if name!="stress":
        M=4 if name=="obstruction" else 3
        assert len(set(G))==len(G) and E not in G
        assert len(G)==len(counts) and set(counts.values())=={M}
        ell=x.get("ell",[1]+[0]*(len(A)-1))
        assert not lin(*zip(ell,A))
        f=lin(*zip(ell,F))
        assert omega(f).get((2,3))==-1
        assert n+1==len(T)
    else:
        input_check(G,F,C)
        assert len(D)-n==93 and max(sum(1 for col in D for row,g in col if row==i) for i in range(len(G)))==49
    print(name,len(G),n,len(D),len(L),sum(map(len,B)),'actual chain identity')
def must_fail(f):
    try:f()
    except (AssertionError,ValueError,IndexError):return
    raise RuntimeError("negative control passed")
def negative():
    s,G,F,C,R,T=read_stress()
    e=load('solution')['words'];p=load('programs');c=load('changes')
    h=deepcopy(p);h['conjugators'][0]=0
    must_fail(lambda:verify_changes(G,e,h,c))
    wrong=deepcopy(p)
    wrong['spelling'][0]=0
    must_fail(lambda:verify_changes(G,e,wrong,c))
    a=deepcopy(c);a['cycles'][0][0]*=-1
    must_fail(lambda:verify_changes(G,e,p,a))
    b=deepcopy(c);b['terms'][0][2]=str(-Q(b['terms'][0][2]))
    must_fail(lambda:verify_changes(G,e,p,b))
    v=list(map(decode,load('correction56')))
    # Change one triangle and keep its vertex set.
    h=next(z for z in v if z)
    i=next(iter(h));h[i]*=-1
    assert list(map(boundary,v))!=list(map(boundary,T))+[{}]*56
    print('PASS 5 modified conjugator, spelling, cycle, coefficient and triangle controls')
if __name__=="__main__":
    for name in ['obstruction','trivalent','stress']:check_file(name)
    negative()
