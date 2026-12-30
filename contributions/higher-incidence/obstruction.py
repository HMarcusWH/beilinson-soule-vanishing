"""Exact lower bounds from alternating determinants and one projected row."""
from files import read
from stress import adversarial
from relators import recover,find_moves,recover_flow
from loop import *
from math import isqrt
import csv

def wedge(a,b):
    v=Counter()
    for i,x in a.items():
        for j,y in b.items():
            if i<j:v[i,j]+=x*y
            if j<i:v[j,i]-=x*y
    return clean(v)

def formal_identity():
    # Coordinates are independent symbols for the six pair determinants.
    for t in permutations(range(4)):
        def L(a,b):return {tuple(sorted([a,b])):1}
        def c(a,b,e):
            A,B,C=L(a,b),L(b,e),L(e,a)
            return lin((1,wedge(A,B)),(1,wedge(B,C)),(1,wedge(C,A)))
        a,b,e,f=t
        x=lin((1,L(b,f)),(1,L(a,e)),(-1,L(a,f)),(-1,L(b,e)))
        y=lin((1,L(e,f)),(1,L(a,b)),(-1,L(a,f)),(-1,L(b,e)))
        beta=wedge(x,y)
        assert beta==lin(*[((-1)**(i+1),c(*omit(t,i)))for i in range(4)])
        if t==tuple(range(4)):base=beta
        assert beta==lin((sign(t),base))
    print('PASS determinant expansion and alternation, 24 permutations')

primes=[p for p in range(2,504)if all(p%i for i in range(2,isqrt(p)+1))]
def vals(n):
    assert n
    c=Counter()
    for m,s in [(abs(n.numerator),1),(n.denominator,-1)]:
        for p in primes:
            if m==1:break
            while m%p==0:c[p]+=s;m//=p
    return clean(c)
def beta(f):
    return lin(*[(v,wedge(vals(cr(t)),vals(1-cr(t))))for t,v in f.items()])
def aug(row):
    c=Counter()
    for (j,h),m in row.items():c[j]+=m
    return clean(c)
def rank(rows):
    echelon={}
    for row in rows:
        a={j:Q(n)for j,n in row.items()if n}
        while a:
            i=min(a)
            if i not in echelon:
                echelon[i]={k:n/a[i] for k,n in a.items()}
                break
            a=lin((1,a),(-a[i],echelon[i]))
    return len(echelon),sorted(echelon)
def both(A,B):
    return [dict([((0,k),n) for k,n in a.items()]+[((1,k),n)for k,n in b.items()])for a,b in zip(A,B)]

def split(G,F,R,T,D):
    # All occurrences have distinct prefixes within each old row and column.
    assert sum(map(len,R))==sum(map(len,D))
    I=[i for i,row in enumerate(D) if len(row)>2]
    dup={i:len(G)+j for j,i in enumerate(I)}
    G1=G+[G[i] for i in I]; F1=F+[{} for i in I]
    n=Counter();R1=[]
    for w in R:
        a=[]
        for x in w:
            i=abs(x)-1;n[i]+=1
            if i in dup and n[i]>2:x=(1 if x>0 else -1)*(dup[i]+1)
            a.append(x)
        R1.append(tuple(a))
    D0=fox(G1,R1)
    for i,k in dup.items():
        assert lin((1,D0[i]),(1,D0[k]))==D[i]
    Y=operator(D0,T)
    R1+=[(i+1,-dup[i]-1)for i in I]
    T1=T+Y[len(G):]
    D1=fox(G1,R1)
    assert operator(D1,T1)==boundary(F1) and not any(operator(D1,boundary(T1)))
    assert delta(G1,F1)==delta(G,F)
    assert max(map(len,D1))==3
    for i in range(len(G)):
        if i not in dup:assert D1[i]==D[i]
        else:assert lin((1,D1[i]),(1,D1[dup[i]]))==D[i]
    assert not lin((1,aug(D1[57])),(1,aug(D1[dup[57]])))
    print('PASS split matrix',len(D1),'x',len(T1),dict(Counter(map(len,D1))),'summed obstruction survives')
def factor(row,P,N):
    # Factor small sums of translates of P-N, allowing both signs.
    t=mul(N,inv(P))
    v=Counter(row);c=Counter()
    while clean(v):
        candidates=[g for g,n in v.items()if n and not v.get(mul(inv(t),g),0)]
        assert candidates
        g=candidates[0];n=v[g]; h=mul(inv(P),g)
        c[h]+=n;v[g]-=n;v[mul(N,h)]+=n
        assert len(c)<30
    assert lin(*[(n,{mul(P,h):1,mul(N,h):-1})for h,n in c.items()])==row
    return clean(c)
def projected(G,F,D):
    # Independently identify the 24 target-equal faces of generator 17.
    u=16
    I=[i for i,g in enumerate(G) if move(g,F[i])==move(G[u],F[i])]
    assert len(I)==24
    # Use the known 8-letter candidate only as a certificate of a factor.
    word=(-380,-261,133,17,-133,-17,380,261)
    row=fox(G,[word])[u]
    P,=[g for (j,g),m in row.items()if m==1]
    N,=[g for (j,g),m in row.items()if m==-1]
    h=mul(inv(P),N);a,b,c,e=h
    assert h!=unit and (a+e)**2==4*(a*e-b*c)
    # Recover the unique F0 boundary from the 8 projected triangles.
    Y=d(lin(*[(1,F[i])for i in I]))
    assert len(Y)==8
    for t in combinations(supp(Y),4):
        v=move(inv(P),{t:Q(1)})
        y=diff(move(P,d(v)),move(N,d(v)))
        if y==Y:break
        if lin((-1,y))==Y:v=lin((-1,v));break
    else:raise AssertionError('no projected tetrahedron')
    assert diff(move(P,d(v)),move(N,d(v)))==Y
    B=lin(*[(1,D[i])for i in I])
    cols={j:factor({g:m for (k,g),m in B.items()if k==j},P,N)for j in sorted({k for k,g in B})}
    extra=clean({j:sum(l.values())for j,l in cols.items()})
    return I,P,N,v,extra
def obstruction():
    formal_identity()
    C=read('pentads.csv'); G,F=adversarial(C)
    R,T,_,_=recover(G,F);D=fox(G,R)
    assert operator(D,T)==boundary(F) and not any(operator(D,boundary(T)))
    assert F[57]=={(7,29,211,4244):1}
    r=cr(next(iter(F[57])))
    assert r==Q(429930,385567) and beta(F[57])[2,11]==1
    assert not aug(D[57]) and {j for j,h in D[57]}=={57}
    print('PASS row 57',r,'b(2,11) = 1, all signed counts zero')
    Z=[1,6,11,39]
    assert not lin(*[(1,aug(D[i]))for i in Z])
    assert [beta(F[i]).get((2,3),0)for i in Z]==[0,8,-2,0]
    print('PASS rows',Z,'b(2,3) = 6, all signed counts sum to zero')
    I,P,N,v,extra=projected(G,F,D)
    print('projected rows',I,'P',list(map(str,P)),'N',list(map(str,N)))
    print('projected F0',str(next(iter(v.values()))),list(map(str,next(iter(v)))),'cr',cr(next(iter(v))),'last row',extra)
    L=[i for i,row in enumerate(D)if len(row)==4]
    assert len(L)==96 and set(I)<=set(L)
    A=[aug(D[i]) for i in L];B=[beta(F[i])for i in L]
    Ar=A+[extra];Br=B+[beta(v)]
    for a,b,n in [(A,B,92),(Ar,Br,93)]:
        ranks=[rank(rows)[0] for rows in [a,b,both(a,b)]]
        assert ranks==[36,n,n],ranks
        print('PASS',len(a),'rows. ranks A, B, joined',ranks,'lower bound',n-36)
    piv=rank(Br)[1]
    with open('minor.csv','w',newline='')as f:
        csvout=csv.writer(f,lineterminator='\n');csvout.writerow(['row']+[str(p)+'/'+str(q)for p,q in piv])
        for i,b in zip(L+['projection'],Br):csvout.writerow([i]+[b.get(k,0)for k in piv])
    assert rank([{k:b.get(k,0)for k in piv}for b in Br])[0]==93
    split(G,F,R,T,D)
if __name__=='__main__':obstruction()
