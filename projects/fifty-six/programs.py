"""Short programs for words in the original 480 slots and in nine involutions."""
from arithmetic import *
from math import isqrt
OPS=[11,12,3,4,13,52,42,47,53]
G=[canon(*map(Q,x)) for x in json.loads(Path("stress.json").read_bytes())['G']]
initial=json.loads(Path("solution.json").read_bytes())
K=[chronological(G,initial['words'][i][:2]) for i in OPS]
assert all(mul(g,g)==one and g!=one for g in K)
O=1151;Y=4756
Z=canon(0,1,1,-O)
def bez(a,b):
    if b<0:
        u,v,g=bez(a,-b);return u,-v,g
    if a<0:
        u,v,g=bez(-a,b);return -u,v,g
    x,y,u,v=1,0,0,1
    while b:
        m=a//b;a,b=b,a%b;x,u=u,x-m*u;y,v=v,y-m*v
    return x,y,a
def power(g,n):
    if not n:return one
    if n<0:return power(inv(g),-n)
    a,b,c,d=g
    if (a+d)**2==4*det(g):
        return canon((a+d)+n*(a-d),2*b*n,2*c*n,(a+d)-n*(a-d))
    assert n.bit_length()<25
    r=one
    while n:
        if n&1:r=mul(r,g)
        g=mul(g,g);n//=2
    return r
class Book:
    def __init__(self,letters):
        self.letters=letters
        self.M=[]; self.ops=[]; self.dict={}
        self.one=self.new(('m',))
    def new(self,key):
        if key in self.dict:return self.dict[key]
        op,*a=key
        if op=='g':g=self.letters[a[0]-1]
        if op=='i':g=inv(self.M[a[0]])
        if op=='m':g=productg(*(self.M[i] for i in a))
        if op=='p':g=power(self.M[a[0]],a[1])
        out=len(self.M);self.M.append(g);self.dict[key]=out;self.ops.append(key);return out
    def times(self,*a):
        v=[x for x in a if x!=self.one]
        if len(v)==1:return v[0]
        return self.new(('m',*v))
    def inv(self,x):
        if x==self.one:return x
        if self.ops[x][0]=='i':return self.ops[x][1]
        return self.new(('i',x))
    def pow(self,x,n):
        if n<0:return self.inv(self.pow(x,-n))
        if n==0 or x==self.one:return self.one
        if n==1:return x
        return self.new(('p',x,n))
    def let(self,i):
        assert 0<abs(i)<=len(self.letters)
        if i<0:return self.inv(self.let(-i))
        return self.new(('g',i))
    def cw(self,w):return self.times(*(self.let(i) for i in reversed(w)))
    def conjugate(self,x,y):return self.times(x,y,self.inv(x))
    def comm(self,x,y):return self.times(self.conjugate(x,y),self.inv(y))
    def verified(self,i,g):
        assert self.M[i]==g,(i,self.M[i],g)
        return i
def multiplier(book,seed,ratios):
    # The input translation is by one in the working coordinate.
    # Each ratio is a pair (integer program index, affine slope).
    @cache
    def divide(d):
        assert d>=1
        if d==1:return seed
        x=max(ratios,key=lambda t:gcd(d,norm(t[1])))
        op,r=x;a,b=r.numerator,r.denominator
        m=gcd(d,abs(a));n=gcd(d,b)
        assert max(m,n)>1,(d,r)
        p,q,k=bez(a,b);assert k==1
        if n>m:
            w=divide(d//n)
            return book.times(book.pow(w,q*(b//n)),book.conjugate(op,book.pow(w,p*(b//n))))
        w=divide(d//m)
        return book.times(book.pow(w,p*(a//m)),book.conjugate(book.inv(op),book.pow(w,q*(a//m))))
    def scale(t):
        t=Q(t)
        return book.pow(divide(t.denominator),t.numerator)
    return scale
def unit_slope(g):
    a,b,c,d=conj(Z,g)
    assert c==0
    return Q(a,d)
def chart_paths():
    F=json.loads(Path("stress.json").read_bytes())['F']
    edges=[]
    for i,(g,f) in enumerate(zip(G,F),1):
        for x in map(Q,f[0][1:]):
            y=act(g,x);edges.append((x,y,i));edges.append((y,x,-i))
    paths={Q(O):()}
    while True:
        more={y:paths[x]+(i,) for x,y,i in reversed(edges) if x in paths and y not in paths}
        if not more:break
        paths.update(more)
    L={}
    for x,y,i in edges[::2]:
        if x not in paths:continue
        w=paths[x]+(i,)+rev(paths[y])
        a=unit_slope(chronological(G,w))
        if abs(a)!=1 and (a not in L or len(w)<len(L[a])):L[a]=w
    return L
def old_book(N):
    b=Book(G)
    a,b2=(b.cw(v) for v in [(3,1,-10),(10,34)])
    v=b.comm(a,b2)
    s=conj(Z,b.M[v])
    t=Q(s[1],s[3]);assert s==U(t) and t
    g1=b.let(1)
    xy=Q(1,Y-O)
    f=conj(U(-xy),conj(Z,G[0]))
    r0=Q(f[1],f[2]);assert f==fl(r0)
    table=chart_paths()
    goals=lcm(N,norm(t),norm(r0),norm(xy),*(abs(g[2]) for g in K[:6]))
    M=goals
    paths=[]
    while M!=1:
        f=max(table,key=lambda s:(gcd(M,norm(s)).bit_length(),-len(table[s]),-norm(s)))
        d=cle(M,norm(f))
        assert d<M,M
        paths.append((b.cw(table[f]),f));M=d
    print('old group uses',len(paths),'slopes, seed',t)
    scl=multiplier(b,v,paths)
    def uz(x):
        return b.verified(scl(x/t),conj(inv(Z),U(x)))
    i0=b.times(uz(-xy),g1,uz(xy))
    @cache
    def u(x):
        x=Q(x)
        return b.verified(b.conjugate(i0,uz(x*r0)),U(x))
    @cache
    def l(x):
        x=Q(x)
        return b.verified(b.conjugate(u(-O),uz(x)),L(x))
    def w(x):
        x=Q(x)
        return b.times(u(x),l(-1/x),u(x))
    def h(x):
        return b.verified(b.times(w(x),w(-1)),diag(x*x))
    return b,u,l,h

def construct():
    R=[Q(-det(g),g[2]**2) for g in K[:6]]
    N=lcm(*P,*(norm(x) for x in R),*(abs(det(g)) for g in K[6:]))
    print('dilation parameter',N,'bits',N.bit_length())
    b,u,l,h=old_book(N)
    q=[]
    for j,g in enumerate(K):
        if j>=6:q.append(b.one);continue
        y=Q(g[0],g[2])
        t=N if j==0 else 1
        off=int(j in (2,3,5))
        q.append(b.times(u(y),h(Q(1,t)),u(-off)))
        R[j]*=t**4
        assert conj(inv(b.M[q[-1]]),g)==conj(U(off),fl(R[j]))
    k=[conj(inv(b.M[x]),g) for x,g in zip(q,K)]
    a=Book(k)
    def ratio(i,j):return a.times(a.let(i),a.let(j))
    t1,t2,v1,v2=ratio(1,2),ratio(2,5),ratio(3,4),ratio(4,6)
    d1=a.comm(t1,v1);d2=a.comm(t2,v2)
    def value(x):
        g=a.M[x]
        t=Q(g[1],g[3])
        assert U(t)==g
        return t
    z1,z2=value(d1),value(d2)
    x,y,d=bez(z1.numerator,z2.numerator)
    assert d==1,d
    e=a.verified(a.times(a.pow(d1,x*z1.denominator),a.pow(d2,y*z2.denominator)),U(1))
    lam=R[0]/R[1]
    assert cle(N,norm(lam))==1
    print('scaled commutators coprime. all prime factors covered.',len(b.ops),len(a.ops))
    make=multiplier(a,e,[(t1,lam)])
    @cache
    def Upper(x):return a.verified(make(x),U(x))
    @cache
    def Lower(x):return a.verified(a.conjugate(a.let(1),Upper(R[0]*x)),L(x))
    def Weyl(x):
        t=Q(x)
        return a.times(Upper(t),Lower(-1/t),Upper(t))
    def Torus(x):return a.times(Weyl(x),Weyl(-1))
    def special(g):
        # Euclidean row operations on the first column of an integral representative.
        m,n,p,r=g
        assert det(g)>0
        w=a.one
        while p:
            k=m//p
            z=a.times(Weyl(-1),Upper(-k))
            m,n,p,r=-p,-r,m-k*p,n-k*r
            w=a.times(z,w)
        t=isqrt(m*r);assert t*t==m*r
        e=a.times(a.inv(w),Torus(Q(m,t)),Upper(Q(n,m)))
        return a.verified(e,g)
    j=a.times(a.let(7),a.let(8),a.let(9))
    x=mul(diag(-1),inv(a.M[j]))
    ref=a.verified(a.times(special(x),j),diag(-1))
    def spelling(v):
        if v[0]=='s':return special(G[v[1]-1])
        if v[0]=='n':return ref
        if v[0]=='d':return Torus(2)
        assert v[0] in ('u','l')
        return (Upper if v[0]=='u' else Lower)(Q(v[1]))
    data=json.loads(Path('changes.json').read_bytes())
    spells=[spelling(v) for v in data['names']]
    print('SLP',len(b.ops),len(a.ops),'macros',len(spells),'involutions',len(K))
    return dict(order=OPS,old=b.ops,conjugators=q,new=a.ops,spelling=spells)
if __name__=="__main__":
    d=construct()
    p=Path('programs.json')
    b=json.dumps(d,separators=(',',':'),sort_keys=True).encode()
    if p.exists():assert b==p.read_bytes()
    else:p.write_bytes(b)
    print('length',len(b))
