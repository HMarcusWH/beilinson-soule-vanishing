"""Crossing repair for the exact ordered input, with no interpolation guesses."""
from collections import Counter,defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import verify as v
from verify import Q, normalize, input_list, pairs, label_values, X, clean, prod
if not __debug__:raise SystemExit("Run without -O.")
def ev(u):
    return (-1)**u[0]*prod(a**n for a,n in u[1])
def invert(u):
    return u[0],tuple((a,-k) for a,k in u[1])
def mprod(*words):
    z=Counter();s=0
    for u in words:
        s^=u[0]
        for a,k in u[1]:z[a]+=k
    return s,tuple(sorted(clean(z).items()))
def cuts():
    w=Counter()
    for perm,k in [((1,3,5,2,4,6),-1),((2,3,5,1,4,6),1),
                   ((1,4,5,2,3,6),1),((2,4,5,1,3,6),-1)]:
        assert set(perm)==set(range(1,7))
        for i in perm[:3]:
            for j in perm[3:]:w[tuple(sorted([i,j]))]+=k
    assert clean(w)=={(1,3):2,(2,3):-2,(1,4):-2,(2,4):2}
    for i,j in pairs(range(1,7)):
        assert sum((i in A)!=(j in A) for A in [(1,)+w for w in pairs(range(2,7))])==6
def auxiliary(a,b):
    # h has endpoint 1. Both residues of every auxiliary lift are forced by the following one.
    assert 0 not in (a,b) and 1 not in (a,b,a*b)
    A=2-1/a-1/b;B=1-a*b;C=2-a-b;D=1-1/(a*b)
    assert B*D-A*C==-(a-1)**2*(b-1)**2/(a*b)
    for i in range(2,60):
        s=Q(i)
        if not (C*s+D) or not (A+B*s):continue
        K=s*(A+B*s)/(C*s+D)
        x=(Q(1),Q(1),a*K,b*K,s,K/(a*b*s))
        assert prod(x)==K**3 and sum(x)==K*sum(1/y for y in x)
        if all(x[k]*x[l]!=K for k,l in pairs(range(6))):return s
    raise AssertionError
def crossing():
    cuts()
    target=Counter();full=Counter();nine=Counter()
    for (_,_,kind),I,B,n in input_list():
        if kind=='2':continue
        labels=label_values(*normalize(tuple(X[t] for t in I)),*normalize(B))
        edges=[i<3<=j for i,j in pairs(range(6))]
        assert mprod(*labels)==mprod(*(w for w,e in zip(labels,edges) if e))==(0,())
        for w,e in zip(labels,edges):
            r=ev(w);assert r*r!=1
            q=n
            if r>1/r:w=invert(w);q=-q
            target[w]+=q*(5*e-3)
            full[w]+=q
            if e:nine[w]+=q
    by=defaultdict(Counter)
    for w,n in clean(target).items():by[ev(w)][w]=n
    for c in (full,nine):
        sums=Counter()
        for w,n in clean(c).items():sums[ev(w)]+=n
        assert not clean(sums)
    assert len(clean(full))==5400 and len(clean(nine))==4500
    assert all(not sum(m.values()) for m in by.values())
    beta=Q(2)
    while 1/beta in by:beta+=1
    choices={a:auxiliary(a,beta) for a in by}
    pairs_list=[]
    for a,d in sorted(by.items()):
        hi=[w for w,n in sorted(d.items()) for _ in range(max(n,0))]
        lo=[w for w,n in sorted(d.items()) for _ in range(max(-n,0))]
        assert len(hi)==len(lo)
        pairs_list.extend(zip(lo,hi))
    return beta,choices,pairs_list,clean(target)
from functools import cache
@cache
def factors(n):
    k=2;out=[]
    while k*k<=n:
        while n%k==0:out.append(Q(k));n//=k
        k+=1
    if n>1:out.append(Q(n))
    return tuple(out)
@cache
def section(a):
    w=((-Q(1),) if a<0 else ())+factors(abs(a.numerator))+tuple(1/t for t in factors(a.denominator))
    r=v.monomial(tuple(w))
    assert ev(r)==a
    return r
@cache
def atom(c):
    return mprod(v.monomial((c,)),invert(section(c)))
def degree(w):return sum(abs(n) for a,n in w[1])
def short_repair():
    beta,choices,_,target=crossing()
    base=v.monomial((beta,))
    total=Counter()
    for w,n in sorted(target.items()):
        r=ev(w);s=section(r)
        steps=[(atom(c),1 if q>0 else -1) for c,q in w[1] for _ in range(abs(q)) if atom(c)!=(0,())]
        while steps:
            options=[]
            for h,t in steps:
                dest=mprod(s,h if t>0 else invert(h))
                options.append((degree(dest),dest,h,t))
            _,y,h,t=min(options);steps.remove((h,t))
            start=s if t>0 else y
            total[h,start,base,choices[r]]+=n*t
            s=y
        assert s==w
    return clean(total)
def verify_crossing():
    beta,choices,_,target=crossing()
    z=short_repair();u=Counter();q=Counter();old=0;new=0
    for (h,a,b,s),n in z.items():
        assert n and ev(h)==1 and ev(b)==beta and s==choices[ev(a)]
        ha=mprod(h,a);hb=mprod(h,b)
        assert ev(ha)==ev(a) and ev(hb)==beta
        u[ha]+=n;u[a]-=n
        q[hb]+=n;q[b]-=n
        old=max(old,degree(a),degree(ha))
        new=max(new,degree(b),degree(hb))
    assert clean(u)==target and not clean(q)
    h,a,b,s=next(iter(z))
    u[a]+=2*z[h,a,b,s];u[mprod(h,a)]-=2*z[h,a,b,s]
    assert clean(u)!=target
    return dict(crossing=4500,full=5400,discrepancy=len(target),fibers=len(choices),
                beta=str(beta),parameters=sorted(set(map(int,choices.values()))),
                blocks=len(z),ordered=4*len(z),maximum_labels=(old,new),atoms=len({h for h,a,b,s in z}))
if __name__=="__main__":print("separate repair",verify_crossing())
