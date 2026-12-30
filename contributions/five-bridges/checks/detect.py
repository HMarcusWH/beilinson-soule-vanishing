"""Finite permutation tests of the common left factor in the original 480-slot replay.
Uses the actual program spelling and the signed-letter convention of decode.py.
"""
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
from math import lcm
import json,sys
def load(path):return json.loads(Path(path+'.json').read_bytes())
if not __debug__:raise RuntimeError('Assertions required')
FIBER=[1,6,11,16,20,22,26,30,34,39,43,44,47,50,53,57,61,62,64,66,68,71,74,75]
def inverse(p):return np.argsort(p)
def vpower(p,n):
    # Return p^n and signed traversal counts of I + p + ... + p^(n-1).
    m=len(p);M=np.zeros((m,m),dtype=np.int64);perm=np.empty(m,dtype=np.int64)
    seen=set()
    for i in range(m):
        if i in seen:continue
        v=[];x=i
        while x not in seen:
            v.append(x);seen.add(x);x=p[x]
        assert x==i
        q,r=divmod(n,len(v))
        for j,t in enumerate(v):
            M[t,v]=q%MOD
            M[t,(v+v)[j:j+r]]+=1
            perm[t]=v[(j+r)%len(v)]
    return perm,M
def product(A,B):
    a,u=A;b,v=B
    return a[b],(u[b]+v)%MOD
def inverted(A):
    a,u=A;b=inverse(a)
    return b,(-u[b])%MOD
def power(A,n):
    a,u=A
    p,M=vpower(a,n)
    return p,(M@u)%MOD
def run(p=59,mod=1009,fiber=FIBER,verbose=True):
    global MOD
    MOD=mod
    assert 1<mod<10**6 and p<1000
    data=load('stress'); prog=load('programs');changes=load('changes');extra=load('solution')['words']
    oldwords=data['R'][:data['previous']]
    I=np.arange(p+1);zero=I*0
    def matrix(row):
        f=list(map(Q,row));scale=lcm(*(x.denominator for x in f))
        a,b,c,d=[int(x*scale)%p for x in f]
        assert (a*d-b*c)%p
        def at(x):
            u,v=(a,c) if x==p else (a*x+b,c*x+d)
            return u*pow(int(v),-1,p)%p if v%p else p
        r=np.array([at(x) for x in range(p+1)])
        assert np.array_equal(np.sort(r),I)
        return r
    G=list(map(matrix,data['G']))
    def signed(g,i):return g[i-1] if i>0 else inverse(g[-1-i])
    # Locate the point annihilating the projected difference via the final word.
    h=I;terms={}
    for i in extra[-1]:
        k=signed(G,i)[h];j=abs(i)-1
        if j in fiber:terms[1 if i>0 else -1]=h if i>0 else k
        h=k
    assert np.array_equal(h,I) and len(terms)==2
    P,N=terms[1],terms[-1]
    a,=np.where(inverse(P)==inverse(N))[0]
    row=zero.copy();row[a]=1
    generators=[(g,row if i in fiber else zero) for i,g in enumerate(G)]
    def val(letters,w):
        t=I,zero
        for i in w:t=product(t,letters[i-1] if i>0 else inverted(letters[-i-1]))
        return t
    def rel(w):
        h,d=val(generators,reversed(w));assert np.array_equal(h,I)
        return d
    assert all(not np.any(rel(w))for w in oldwords+extra)
    # First grammar spells the h_j in the original alphabet using actual inverses.
    old=[]
    for op,*v in prog['old']:
        if op=='g':t=generators[v[0]-1]
        elif op=='m':
            t=I,zero
            for j in v:t=product(t,old[j])
        elif op=='i':t=inverted(old[v[0]])
        else:assert op=='p';t=power(old[v[0]],v[1])
        old.append(t)
    h=[old[j]for j in prog['conjugators']]
    K=[val(generators,reversed(extra[j][:2]))for j in prog['order']]
    k=[product(product(inverted(y),x),y)for x,y in zip(K,h)]
    for g,_ in k:assert np.array_equal(g[g],I)
    # Second grammar: positive words in involutions. Inverse means reverse order.
    tab={};children={};sums={}
    for j,(op,*v) in enumerate(prog['new']):
        for rev in (0,1):
            t=I,zero
            if op=='g':t=k[v[0]-1]
            elif op=='p':
                s,u=tab[v[0],rev];b,M=vpower(s,v[1])
                t=b,(M@u)%MOD;sums[j,rev]=M
            else:
                if op=='i':seq=[(v[0],1-rev)]
                else:
                    assert op=='m'
                    seq=[(l,rev)for l in (reversed(v)if rev else v)]
                children[j,rev]=seq
                for l in seq:t=product(t,tab[l])
            tab[j,rev]=t
    def macro(i):return prog['spelling'][abs(i)-1],int(i<0)
    A=[]
    for i,x in enumerate(changes['names']):
        t=tab[macro(i+1)]
        if x[0]=='s':
            assert np.array_equal(generators[x[1]-1][0],t[0])
            t=generators[x[1]-1]
        A.append(t)
    dc=[]
    for w in changes['cycles']:
        b,v=val(A,w)
        assert np.array_equal(b,I);dc.append(v)
    # An occurrence of an involution in the shift receives the cycle derivative
    # translated by the preceding prefix. Aggregate linearly before descending.
    n=lcm(*(Q(c).denominator for _,_,c in changes['terms']))
    initial=np.zeros((len(changes['shifts']),p+1),dtype=np.int64)
    for i,j,c in changes['terms']:initial[j]-=int(Q(c)*n)*dc[i]
    initial%=mod
    incoming={j:zero.copy()for j in tab}
    for v,w in zip(initial,changes['shifts']):
        for i in w:
            l=macro(i)
            incoming[l]+=v
            v=v[tab[l][0]]
    gamma=[zero.copy() for j in h]
    for j in reversed(range(len(prog['new']))):
        op,*u=prog['new'][j]
        for rev in (0,1):
            y=(j,rev);v=incoming[y]%mod
            if op=='g':gamma[u[0]-1]+=v
            elif op=='p':incoming[u[0],rev]+=(sums[y]@v)%mod
            else:
                for l in children[y]:
                    incoming[l]+=v
                    v=v[tab[l][0]]
    final=[];test=zero.copy()
    for j,w,v,g,s in zip(prog['order'],K,gamma,h,k):
        test+=v-v[s[0]]
        Pj=product(product(g,(I,v%mod)),inverted(g))
        z=power(val(generators,reversed(extra[j])),2*n)
        for t in (Pj,inverted(w),inverted(Pj),w):z=product(z,t)
        assert np.array_equal(z[0],I)
        # Complementary calculation in the module, independent of commutator spelling
        assert np.array_equal(z[1],(v-v[s[0]])[inverse(g[0])]%mod)
        final.append(z[1])
    assert np.array_equal(test%mod,(n*val(A,changes['target'])[1])%mod)
    out={}
    for j,v in zip(prog['order'],final):
        supp=np.flatnonzero(v)
        out[j]=(len(supp),int(supp[0]) if len(supp) else -1,int(v[supp[0]]) if len(supp) else 0)
    if verbose:
        print('point prime',p,'coefficient modulus',mod,'fixed covector point',int(a),'original and 57 additions all annihilated')
        print('zero-based changed slot : (nonzero coordinates, first coordinate, value)')
        print(out)
    return int(a),out,np.array(final)
if __name__=='__main__':run()
