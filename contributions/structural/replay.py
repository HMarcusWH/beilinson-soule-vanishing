"""Exact rational-function witnesses for the note. Run normally with Python 3 and SymPy 1.14.
Labels are reduced in QQ(T) and compared up to inversion. No point sampling.
"""
from functools import lru_cache
from itertools import combinations, count
from math import prod
from fractions import Fraction as Q
import sympy as sp
from sympy.polys.fields import field
if not __debug__:
    raise RuntimeError("Run without -O so that verification remains enabled.")
F,T = field("T",sp.QQ)
one=F(1)
edges=list(combinations(range(6),2))
cross=[ij for ij in edges if ij[0]<3<=ij[1]]
internal=[ij for ij in edges if ij not in cross]
prism=internal+[(0,3),(1,4),(2,5)]

@lru_cache(None)
def bar(p):
    def sub(v): return F(v.compose(T.numer,(1-T).numer))
    return sub(p.numer)/sub(p.denom)

@lru_cache(None)
def val(p,i=1):
    return p.numer.evaluate(T.numer,i)/p.denom.evaluate(T.numer,i)

def eps(p): return p/bar(p)
def line(a,b): return a*(1-T)+b*T
def l(a): return line(1,a)
def g(a,b): return l(a)*l(b)/l(a*b)

def check(C):
    x,K=C
    assert prod(x)==K**3 and sum(x)==K*sum(1/t for t in x)
    assert all(t*bar(t)==1 and val(t)*val(t,0)==1 for t in x+(K,))
    assert all(val(w)!=1 for w in labs(C))
    return C

def labs(C,es=edges):
    return labtuple(C,tuple(es))

@lru_cache(None)
def labtuple(C,es):
    x,K=C
    return tuple(x[i]*x[j]/K for i,j in es)

@lru_cache(None)
def endpoint(C):
    x,K=C
    return tuple(val(t)/val(x[0]) for t in x)+(val(K)/val(x[0])**2,)

def pentad(u,v):
    a,c,b,d,G=map(eps,(u,1-v,1-u,v,u-v))
    return check(((a,c,a*c*b/G,a*c*d/G,b*d/G,b*d),a*c*b*d/G))

def add(d,k,a):
    d[k]=d.get(k,Q(0))+a
    if not d[k]: del d[k]

@lru_cache(None)
def orient(t):
    s=1/t
    if s==t: return t,0
    return (t,1) if str(t)<str(s) else (s,-1)

def push(chain,es=edges):
    d={}
    for m,C in chain:
        for t in labs(C,es):
            name,sign=orient(t)
            if sign: add(d,name,m*sign)
    return d

def ev(chain):
    d={}
    for m,C in chain: add(d,endpoint(C),m)
    return d

def neg(chain):
    return [(-m,C) for m,C in chain]

def reorder(C,indices):
    x,K=C
    return tuple(x[i] for i in indices),K

def cut(C,I):
    return reorder(C,list(I)+[i for i in range(6) if i not in I])

def avg(C):
    return [(Q(1,10),cut(C,(0,i,j))) for i,j in combinations(range(1,6),2)]

def four(h,a,b,nine=cross):
    # Return p with N(p)=[ha]-[a]-[hb]+[b], Gamma(p)=ev(p)=0.
    assert val(h)==1 and all(val(t)!=1 for t in (a,b,h*a,h*b,h*a*b))
    A,B,C,D=1+h-1/a-1/b,1-h*a*b,1+1/h-a-b,1-1/(h*a*b)
    for k in count(2):
        s=eps(l(k))
        if not val(A+B*s) or not val(C*s+D): continue
        K=s*(A+B*s)/(C*s+D)
        X=((h,one,a*K,b*K,s,K/(h*a*b*s)),K)
        if all(val(t)!=1 for t in labs(X)): break
    check(X)
    from itertools import permutations
    def w(i,j): return int(tuple(sorted((i,j))) in nine)
    for i,j,k,l0,r,t in permutations(range(6)):
        scale=w(i,k)-w(j,k)-w(i,l0)+w(j,l0)
        if abs(scale)==2: break
    else: raise ValueError("use a cubic graph on six vertices")
    p=[]
    for a0,b0 in [(0,0),(1,0),(0,1),(1,1)]:
        order=[None]*6
        order[i],order[j],order[k],order[l0],order[r],order[t]=a0,1-a0,2+b0,3-b0,4,5
        p.append((Q((-1)**(a0+b0),scale),reorder(X,order)))
    assert not ev(p) and not push(p)
    return p

def restore(C1,C0,nine=cross):
    assert set(nine)<=set(edges) and len(set(nine))==len(nine)==9
    assert all(sum(i in e for e in nine)==3 for i in range(6))
    assert endpoint(C1)==endpoint(C0)
    pairs=[(w/a,a) for w,a in zip(labs(C1,nine),labs(C0,nine)) if w!=a]
    assert prod(h for h,a in pairs)==1
    for j in count(2):
        b=eps(l(j))
        if all(val(a)*j!=1 for h,a in pairs): break
    out=[]
    for h,a in pairs:
        out.extend(four(h,a,b,nine))
        b=b*h
    assert b==eps(l(j))
    delta=[(1,C1),(-1,C0)]
    assert not ev(out) and not push(out)
    assert push(out,nine)==push(delta,nine)
    return out

def identities():
    a,b,h,s=sp.symbols('a b h s')
    A,B,C,D=1+h-1/a-1/b,1-h*a*b,1+1/h-a-b,1-1/(h*a*b)
    K=s*(A+B*s)/(C*s+D)
    x=[h,1,a*K,b*K,s,K/(h*a*b*s)]
    assert sp.cancel(B*D-A*C+(a-1)*(b-1)*(a*h-1)*(b*h-1)/(a*b*h))==0
    assert sp.cancel(prod(x)-K**3)==0 and sp.cancel(sum(x)-K*sum(1/t for t in x))==0
    assert sp.cancel(K*K.subs({w:1/w for w in (a,b,h,s)},simultaneous=True)-1)==0
    assert sp.expand((1-s+a*s)*(1-s+b*s)-(1-s+a*b*s)-(a-1)*(b-1)*s*(s-1))==0
    print("PASS  determinant, product, trace, norm, elementary move, symbolic over QQ")

def coherent_deletions(u,v,w):
    # Normalize each deletion of infinity,0,1,u,v,w in that order.
    return [((z-1)*u/(z*(u-1)) for z in (v,w)),
            ((z-1)/(u-1) for z in (v,w)),
            (z/u for z in (v,w)),(v,w),(u,w),(u,v)]

def demo():
    u,v,w=line(2,11),line(5,19),line(13,43)
    C0=pentad(u,v)
    C1=pentad(g(2,5)*u,v)
    c=[(1,C1),(-1,C0)]
    p=restore(C1,C0)
    # Exact factorization of one normalized rational unit, over QQ here.
    pars=[2,3,7,11]
    den=[22,21]
    def collect(L):
        a=L[0]; out=one
        for b in L[1:]:
            out *= g(a,b)
            a *= b
        return out
    assert prod(pars)==prod(den)
    assert prod(map(l,pars))/prod(map(l,den))==collect(pars)/collect(den)
    print("PASS  multiplicative telescoping with nonconstant denominator")
    alt=restore(C1,C0,prism)
    assert not push(c+neg(alt),prism) and push(c+neg(alt))==push(c)
    print("PASS  triangular prism, auxiliary reordering terms =",len(alt))
    repaired=c+neg(p)
    assert push(c) and push(c,cross) and not ev(repaired)
    assert not push(repaired,cross) and push(repaired,internal)==push(c)
    assert push(c+p,cross)  # reversed sign must fail
    assert not push([(1,C0),(1,pentad(v,u))])
    print("PASS  elementary correction, original nonzero rows (full, nine) =",len(push(c)),len(push(c,cross)))
    print("PASS  reordering terms =",len(p),", repaired rows (endpoint, nine, six) =",len(ev(repaired)),len(push(repaired,cross)),len(push(repaired,internal)))
    print("PASS  wrong sign rejected, swapping the two arguments negates Gamma")
    # Use genuine nonzero endpoint data. Compare the three moving deletions
    # using naive linear lifts against a coherent reference.
    coherent=[]; naive=[]; cols=[]
    def interp(p): return line(val(p,0),val(p))
    for j,(a,b) in enumerate(coherent_deletions(u,v,w)):
        m=(-1)**j
        old=pentad(a,b)
        mid=pentad(interp(a),b)
        new=pentad(interp(a),interp(b))
        coherent.append((m,old)); naive.append((m,new))
        for t,s in ((new,mid),(mid,old)):
            if t!=s: cols.append([(m,t),(-m,s)])
    assert ev(naive)==ev(coherent) and len(ev(naive))==6
    assert not push(coherent) and push(naive)
    assert all(not ev(col) for col in cols)
    def matrix(vs):
        names=sorted(set().union(*vs),key=str)
        return sp.Matrix([[v.get(a,0) for v in vs] for a in names])
    y=push(naive)
    M=matrix([push(col) for col in cols]+[y])
    L,R=M[:,:-1],M[:,-1]
    truncated=L[:,:-1]
    separators=[p for p in truncated.T.nullspace() if (p.T*R)[0]]
    assert separators
    f=separators[0]/(separators[0].T*R)[0]
    assert f.T*truncated==sp.zeros(1,truncated.cols) and (f.T*R)[0]==1
    print("PASS  dual obstruction for the first five columns disappears after enlargement")
    sol,params=L.gauss_jordan_solve(R)
    sol=sol.subs({a:0 for a in params})
    assert L*sol==R
    corr=[(Q(r)*m,C) for r,col in zip(sol,cols) for m,C in col if r]
    assert not ev(corr) and not push(naive+neg(corr))
    print("PASS  deletion example, nonzero endpoint terms =",len(ev(naive)),", naive full residual rows =",len(y))
    print("PASS  move matrix shape =",L.shape,", rank =",L.rank(),", augmented rank =",M.rank(),", solution =",list(sol))
    assert not push([item for m,C in coherent for item in [(m*n,Y) for n,Y in avg(C)]],cross)
    print("PASS  ten-cut average kills the nine on the coherent cycle")
    # Construct a starting chain with N=0 and the above nonzero six residual.
    anchor=[(m*n,Y) for m,C in coherent for n,Y in avg(C)]
    start=anchor+repaired
    result=start+neg(c)+p
    assert not push(start,cross) and push(start,internal)
    assert ev(result)==ev(start) and ev(result)
    assert not push(result,cross) and not push(result,internal)
    print("PASS  planted residual with nonzero endpoint stayed fixed, final nine and six both zero")

if __name__=="__main__":
    identities()
    demo()
