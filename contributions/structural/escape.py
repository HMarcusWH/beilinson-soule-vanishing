"""Hit a certified private row and force every other endpoint off the archived support."""
from fractions import Fraction as Q
from math import prod
from itertools import count
import csv
from replay import T,F,eps,l,one,val,line,pentad,push,ev,orient
from paired import labels
if not __debug__: raise RuntimeError("Run without -O")

def theta(w): return T+(1-T)*w

def escape(w,w2,forbidden):
    """QQ(T) version. Enumerates a finite-height box for the three free scalars."""
    a=Q(str(val(w)))
    assert a==Q(str(val(w2))) and a!=1 and w!=w2 and eps(theta(w))==w and eps(theta(w2))==w2
    forbidden={Q(x) for x in forbidden}|{Q(a),Q(1)}
    forbidden.update(1/x for x in list(forbidden))
    for height in count(3):
        for c in range(2,height+1):
            if Q(c)==a: continue
            b=(1-Q(c))/(1-Q(c)/Q(a))
            if b in forbidden or b/Q(a) in forbidden:continue
            for v0 in range(2,height+1):
                if v0==Q(c)/Q(a):continue
                for v1 in range(2,height+1):
                    if v1==c or v1==v0 or max(c,v0,v1)!=height:continue
                    p=(Q(c)/Q(a),Q(v0));q=(Q(c),Q(v1))
                    raw=labels_unchecked(p,q)
                    if any(t in forbidden for t in raw):continue
                    v=line(v0,v1)
                    x=pentad(c*theta(w),v);z=pentad(c*theta(w2),v)
                    chain=[(1,z),(-1,x)]
                    assert not ev(chain)
                    out=push(chain)
                    old={t:m for t,m in out.items() if Q(str(val(t))) in forbidden}
                    want={}
                    for t,m in [(w,1),(w2,-1)]:
                        name,sgn=orient(t)
                        if sgn:want[name]=want.get(name,0)+sgn*m
                    assert old=={t:m for t,m in want.items() if m}
                    return chain,(c,v0,v1),out

def labels_unchecked(p,q):
    u,v=p;U,V=q
    a,b,c,d,e=U/u,(1-U)/(1-u),(1-V)/(1-v),V/v,(U-V)/(u-v)
    # Keep the two non-target entries of the first triangle and all
    # entries of the three mixed triangles. Check the v triangle separately.
    if d==1 or c==1 or d==c: return [Q(1)]
    return [b,b/a,d/a,e/a,e/d,b*d/(a*c),e/(a*c),e/(b*d),b/c,e/c,e/b]

if __name__=="__main__":
    with open('frame-pivots.csv') as f: r=next(csv.DictReader(f))
    w=prod((eps(l(Q(z))) for z in r['row_factors'].split()),start=one)
    w2=eps(l(Q(str(val(w)))))
    assert w!=w2
    D=set()
    with open('paired-endpoints.csv') as f:
        for i,h,fam,coeff,u,v,x,y in list(csv.reader(f))[1:]:
            D.update(labels((Q(u),Q(v)),(Q(x),Q(y))))
    D.update(1/t for t in list(D))
    assert Q(str(val(w))) in D
    chain,params,out=escape(w,w2,D)
    print("PASS  hit column zero's private row, ordered endpoint change = 0")
    print("forbidden endpoint values including inverses =",len(D),", selected c,v0,v1 =",params)
    print("full nonzero rows =",len(out),", rows on forbidden fibers =",sum(Q(str(val(t))) in D for t in out))
    print("PASS  restriction to old endpoint fibers is exactly the target label minus its reference")
