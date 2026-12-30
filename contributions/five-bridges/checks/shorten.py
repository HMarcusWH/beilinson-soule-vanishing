"""Re-encode the two grammars of Fifty-six.zip. Run in an extracted copy.
Only uses the original publications' input, with no change to the original files.
"""
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path.cwd()))
import programs as pg
from fractions import Fraction as Q
from math import gcd,lcm
from functools import cache
from unittest.mock import patch
from contextlib import redirect_stdout
import io
if not __debug__:raise RuntimeError('Assertions required')
def unit(b,i):
    a,z,c,d=b.M[i];assert c==0
    return Q(a,d)
def horner(b,w,n,D,r):
    a,q=r.numerator,r.denominator
    A=abs(a);assert A>q
    terms=[]
    while abs(n)>A*A//(A-q):
        m=(n+A//2)%A-A//2
        nxt=((n-m)//a)*q
        assert abs(nxt)<abs(n) and n==m+r*nxt
        terms.append(m);n=nxt
    out=[D]*len(terms)+[b.pow(w,n)]
    for m in reversed(terms):out.extend([b.inv(D),b.pow(w,m)])
    return b.times(*out)

def old(b,seed,ratios):
    # In the Z chart the seed is U(t). Spell U(tx) for arbitrary required x.
    D=b.cw((59,18));r=pg.unit_slope(b.M[D]);assert r==Q(-208,183)
    allr=ratios+[(b.inv(i),1/u) for i,u in ratios]
    @cache
    def times(n):return horner(b,seed,n,D,r)
    @cache
    def scale(x):
        x=Q(x);d=x.denominator
        if not x:return b.one
        words=[]
        for i,u in allr:
            e=0
            while (g:=gcd(d,u.denominator))>1:d//=g;e+=1
            if e:words.append((b.times(*([i]*e)),u**e))
        assert d==1
        M=lcm(*(u.denominator for _,u in words))
        a=[int(M*u) for _,u in words];gs=[M]
        for y in a:gs.append(gcd(gs[-1],y))
        assert gs[-1]==1 and M%x.denominator==0
        n=int(x*M);pieces=[]
        for j in reversed(range(len(a))):
            i,u=words[j];h=gs[j+1];m=gs[j]//h
            c=((n//h)*pow(a[j]//h,-1,m)+m//2)%m-m//2
            n-=c*a[j]
            assert n%gs[j]==0
            if c:pieces.append(b.conjugate(i,times(c)))
        return b.times(times(n//M),*pieces)
    return scale

def new(b,seed,ratios,M):
    (D,lam),=ratios
    assert unit(b,D)==lam and lam.denominator==1 and pg.cle(M,abs(int(lam)))==1
    # Two independent unipotents, not a nested power of the unit translation.
    def ratio(i,j):return b.times(b.let(i),b.let(j))
    t=ratio(2,5);E=b.inv(t);r=unit(b,E)
    f=b.comm(D,ratio(3,4));g=b.comm(t,ratio(4,6) if len(b.letters)!=5 else ratio(3,4))
    def amount(i):
        a,u,c,d=b.M[i];z=Q(u,d);assert b.M[i]==pg.U(z);return z
    z,y=amount(f),amount(g)
    A,B,J=pg.bez(z.numerator,y.numerator);assert pg.cle(J,abs(int(lam)))==1
    @cache
    def basic(x):
        x=Q(x);t=x
        div=0
        assert pg.cle(t.denominator,abs(int(lam)))==1
        while t.denominator!=1 or int(t)%J:t*=lam;div+=1
        assert t.denominator==1
        a=(A*(int(t)//J))%abs(y.numerator)
        if 2*a>abs(y.numerator):a-=abs(y.numerator)
        v=(int(t)-a*z.numerator)//y.numerator
        a*=z.denominator;v*=y.denominator
        assert a*z+v*y==t
        w=b.times(horner(b,f,a,E,r),horner(b,g,v,E,r))
        if div:w=b.conjugate(b.times(*([b.inv(D)]*div)),w)
        return b.verified(w,pg.U(x))
    R=Q(b.M[b.let(1)][1],b.M[b.let(1)][2])
    def weyl(t):
        u=basic(t)
        return b.times(u,b.conjugate(b.let(1),basic(-R/t)),u)
    four=b.verified(b.times(weyl(2),weyl(-1)),pg.diag(4))
    # Chunk several base-4 digits per operation.
    jump=4
    H=b.times(*([four]*jump));base=4**jump
    assert unit(b,H)==base
    small=basic(Q(1,M));one=basic(1)
    @cache
    def scale(x):
        x=Q(x)
        if x.denominator==1:return horner(b,one,int(x),H,Q(base))
        assert M%x.denominator==0
        return horner(b,small,int(x*M),H,Q(base))
    return scale

def prune(p,key,root):
    ops=p[key];keep=set(p[root])
    def deps(op,v):return [] if op=='g' else v if op=='m' else v[:1]
    for i in reversed(range(len(ops))):
        if i in keep:keep.update(deps(ops[i][0],ops[i][1:]))
    ids={i:j for j,i in enumerate(sorted(keep))}
    out=[]
    for i in sorted(keep):
        op,*v=ops[i];q=deps(op,v)
        out.append([op,*[ids[j] for j in q],*v[len(q):]])
    p[key]=out;p[root]=[ids[j] for j in p[root]]
def construct():
    original=pg.multiplier
    den=[]
    def plan(b,s,v):
        w=original(b,s,v)
        if len(v)>1:return w
        def call(x):
            den.append(Q(x).denominator);return w(x)
        return call
    with patch.object(pg,'multiplier',plan),redirect_stdout(io.StringIO()):pg.construct()
    M=lcm(*den)
    print('upper requests',len(den),'common denominator',M)
    def replace(b,s,v):
        if len(b.letters)==480:return old(b,s,v)
        assert len(b.letters)==9
        return new(b,s,v,M)
    with patch.object(pg,'multiplier',replace):p=pg.construct()
    prune(p,'old','conjugators');prune(p,'new','spelling')
    print('used nodes',len(p['old']),len(p['new']))
    return p
if __name__=='__main__':
    out=Path(sys.argv[1]) if len(sys.argv)>1 else Path('short.json')
    assert out.resolve()!=Path('programs.json').resolve()
    p=construct();raw=json.dumps(p,separators=(',',':'),sort_keys=True).encode()
    if out.exists():assert out.read_bytes()==raw
    else:out.write_bytes(raw)
