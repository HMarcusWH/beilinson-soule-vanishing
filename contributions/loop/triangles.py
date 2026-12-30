"""Finite transposition repair in factored norm-one units over QQ.
A word denotes (-1)^s times the product of epsilon(1-T+cT)^n.
"""
from termination import *
from math import prod

def word(signbit,pairs):
    ex=Counter()
    for c,n in pairs:
        assert c
        if c==1: continue
        if c==-1:signbit+=n;continue
        r=min(c,1/c)
        ex[r]+=n if c==r else -n
    return (signbit%2,tuple(sorted((c,n) for c,n in ex.items() if n)))
def lin(c):return word(0,[(Q(c),1)])
def mul(*W):return word(sum(w[0] for w in W),[v for w in W for v in w[1]])
def rev(w):return (w[0],tuple((c,-n) for c,n in w[1]))
def end(w):return Q((-1)**w[0])*prod(c**n for c,n in w[1])
def add(D,w,m):
    v=rev(w)
    if w!=v: D[min(w,v)]+=m if w<v else -m
def tri(D,p,q,m):
    assert all(abs(end(w))!=1 for w in (p,q,mul(p,q)))
    add(D,p,m);add(D,q,m);add(D,mul(p,q),-m)
def initial():
    for m,a,b in transposition():
        u,v=a[3:]
        p=lin((1-v)/(1-u));q=lin(u/v)
        assert Q((1-end(p))/(1-end(mul(p,q))))==v and end(q)*v==u
        yield m,p,q
def residual():
    D=Counter()
    for m,p,q in initial():tri(D,p,q,m//3)
    return {w:m for w,m in D.items() if m}
def make_pairs():
    # Orient all the occurrences within one endpoint-inversion orbit the same way.
    pos=defaultdict(list);neg=defaultdict(list)
    for w,m in sorted(residual().items()):
        if end(w)>1/end(w):w,m=rev(w),-m
        (pos if m>0 else neg)[end(w)].extend([w]*abs(m))
    assert set(pos)==set(neg)
    for a in sorted(pos):
        assert len(pos[a])==len(neg[a])
        yield from zip(pos[a],neg[a])
def repairs():
    pairs=list(make_pairs())
    avoid={abs(end(a)) for a,b in pairs}
    t=Q(2)
    while t in avoid:t+=1
    B=lin(t)
    for new,old in pairs:
        q=mul(B,rev(old))
        assert end(new)==end(old) and abs(end(q))!=1
        yield 3,new,q
        yield -3,old,q
        B=mul(new,q)
    assert B==lin(t)

def direct(D,p,q,m):
    # The 15 labels via the slope pairs for a, bar a.
    # (a1,c1),(b1,d1),(1,g1) = (1/q,1/p),(p,q),(1,-1)
    A=(rev(q),rev(p));B=(p,q);F=(lin(1),lin(-1))
    for J,K in ((A,B),(B,F),(F,A)):
        for t in J:
            for u in K:add(D,mul(t,rev(u)),m)
    for J,K in ((F,B),(A,F),(B,A)):add(D,mul(*J,rev(mul(*K))),m)

def run():
    base=Counter();adj=Counter();ep=Counter();R=Counter()
    for m,p,q in initial():
        direct(base,p,q,m);tri(R,p,q,m)
    for m,p,q in repairs():
        direct(adj,p,q,m);tri(R,p,q,-m)
        ep[end(p),end(q)]+=m
    assert not any(ep.values()) and not any(R.values()) and base==adj
    print('PASS  affine transposition residual rows before repair =',sum(bool(m) for m in base.values()))
    print('PASS  transposition repair pairs =',len(list(make_pairs())),', exact residual rows after repair = 0')
    print('PASS  ordered repair endpoint zero and common baseline returned exactly')
if __name__=='__main__':run()
