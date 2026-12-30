"""Construct a sparse identity in the projective group ring.
The independent checker reads only the resulting identity.
Products below are ordinary matrix products. Internal letter names start at one.
"""
from arithmetic import *

G0=[canon(*map(Q,x)) for x in json.loads(Path("stress.json").read_bytes())['G']]
word0=json.loads(Path("solution.json").read_bytes())['words'][-1]
surface=tuple(reversed(reverse_cyclic(word0,3)))
alphabet={};letters=[None]
# One symbol per rational elementary lift or original core slot.
def atom(key,g):
    if key not in alphabet:
        alphabet[key]=len(letters)
        letters.append((key,g))
    i=alphabet[key];assert letters[i][1]==g
    return Word((i,))
@lru_cache(120000)
def evaluate(w):
    g=one
    for i in w:
        a=letters[abs(i)][1]
        g=mul(g,a if i>0 else inv(a))
    return g
class Word(tuple):
    def __mul__(self,y):
        if not isinstance(y,Word):return NotImplemented
        n=0
        while n<len(self) and n<len(y) and self[-1-n]==-y[n]:n+=1
        return Word(self[:len(self)-n]+y[n:])
    def __neg__(self):return Word(rev(self))
    def __pow__(self,n):
        if n<0:return (-self)**(-n)
        r=I
        for i in range(n):r=r*self
        return r
    @property
    def g(self):return evaluate(self)
I=Word()
def core(i):return atom(('s',i),G0[i-1])
def cmt(a,b):return a*b*(-a)*(-b)
def raw(a,t):
    t=Q(t);assert t
    if t<0:return -raw(a,-t)
    return atom((a,str(t)),U(t) if a=='u' else L(t))
neg=atom(('n',),diag(-1))
d2=atom(('d',),diag(4))
# Central changes F(r)(g-1), with r a relation. The right factors
# are supplied as words, so their membership in the acting subgroup is explicit.
def move(r,w):
    if not r or not w or w.g==one:return {}
    assert r.g==one
    if -r<r:return {(-r,w):-1}
    return {(r,w):1}
class Eq:
    def __init__(self,x,y,d=None):
        assert x.g==y.g,(x,y,x.g,y.g)
        self.x=x;self.y=y;self.d=d or {}
    def before(self,z):return Eq(z*self.x,z*self.y,self.d)
    def after(self,z):return Eq(self.x*z,self.y*z,plus(self.d,move((-self.y)*self.x,z)))
    def flip(self):return Eq(self.y,self.x,lin((-1,self.d)))
    def inverse(self):
        return Eq(-self.x,-self.y,lin((-1,self.d),(-1,move((-self.y)*self.x,-self.x))))
    def __mul__(self,p):
        t=self.after(p.x)
        return Eq(t.x,self.y*p.y,plus(t.d,p.d))
    def __rshift__(self,p):
        assert self.y==p.x,("middle",self.y,p.x)
        return Eq(self.x,p.y,plus(self.d,p.d))
def same(a):return Eq(a,a)
def replace_comm(a,b,x,y):
    # Compare commutators whose arguments agree projectively.
    assert a.g==x.g and b.g==y.g
    t=(-a)*(-b);r=(-x)*a;s=(-y)*b
    return Eq(cmt(a,b),cmt(x,y),lin((1,move(r,b*t)),(-1,move(r,t)),(1,move(s,t)),(-1,move(s,-b))))
def translate_comm(a,b,f):
    # The two images lie on one root group, dilated by a factor of four.
    h=cmt(a,b)
    e=replace_comm(a**4,b**4,f*a*(-f),f*b*(-f))
    assert e.y==f*h*(-f)
    proof=[(1,e.d),(1,move(h,-f))]
    for i,j in product(range(4),repeat=2):
        proof.append((-1,move(h,-((a**i)*(b**j)))))
    return Eq(h,I,lin((Q(1,15),lin(*proof))))
@cache
def root(a,x):
    x=Q(x)
    if not x:return I
    if x<0:return -root(a,-x)
    return cmt(raw(a,x/2),neg)
def u(x):return root('u',x)
def l(x):return root('l',x)
@cache
def canonical(a,x):
    # Rewrite a commutator on a possibly negative parameter.
    x=Q(x)
    if not x:return same(I)
    if x>0:return same(root(a,x))
    h=raw(a,x/2)
    s=cmt(h,neg)
    assert h*(-root(a,-x))*(-h)==s
    # h and -root(a,-x) are translations with a common end.
    B=-root(a,-x)
    return translate_comm(h,B,d2 if a=='u' else -d2).after(B)
@cache
def add(a,x,y):
    x,y=Q(x),Q(y)
    if not x or not y or not x+y:return same(root(a,x+y))
    A=raw(a,x/2);B=raw(a,y/2);C=raw(a,(x+y)/2)
    e=canonical(a,x).flip()*canonical(a,y).flip()
    f=translate_comm(B,cmt(A,neg),d2 if a=='u' else -d2)
    # [BA,T] = B[A,T]B^-1 [B,T].
    return e >> f.after(cmt(A,neg)*cmt(B,neg)).flip() >> replace_comm(B*A,neg,C,neg) >> canonical(a,x+y)
def actroot(w,a,x,b,y):
    x,y=Q(x),Q(y)
    if not x:return same(I)
    p=canonical(a,x).flip().before(w).after(-w)
    h=w*raw(a,x/2)*(-w)
    return p >> replace_comm(h,w*neg*(-w),raw(b,y/2),neg) >> canonical(b,y)
def W(x):
    x=Q(x);return u(x)*l(-1/x)*u(x)
def H(x):return W(x)*(-W(1))
@cache
def alt(x):
    x=Q(x)
    # L(-1/x) W(x) U(-x) = W(x).
    e=actroot(W(x),'u',-x,'l',1/x)
    return e.before(l(-1/x)).after(W(x)).flip()
@cache
def square(x):
    x=Q(x)
    e=actroot(neg,'u',x,'u',-x)*actroot(neg,'l',-1/x,'l',1/x)*actroot(neg,'u',x,'u',-x)
    assert e.x==neg*W(x)*(-neg) and e.y==-W(x)
    y=e*e
    return Eq(W(x)**2,I,lin((Q(1,2),y.d),(-Q(1,2),move(W(x)**2,-neg))))
def winv(x):return square(x).after(-W(x))
@cache
def conjugateW(x,y):
    x,y=Q(x),Q(y)
    w=W(x);z=x*x/y
    a=actroot(w,'u',y,'l',-1/z)
    b=actroot(w,'l',-1/y,'u',z)
    return (a*b*a)>>alt(z).flip()


@cache
def sandwich(a,b):
    a,b=Q(a),Q(b)
    mid=winv(1).flip().after(W(b)*(-W(1))) >> conjugateW(1,b)
    e=mid.before(W(a)).after(H(a))
    f=winv(a).before(W(a)*W(1/b)).after(-W(1))
    return e>> f >> conjugateW(a,1/b).after(-W(1))
def hh(x):return sandwich(x,1)
def comm_pair(p,q):
    # Scalar basis coefficient for the unnormalised commutator.
    if p==q:return {}
    if p<q:return {(p,q):1}
    return {(q,p):-1}
def comm_signed(p,i,q,j):
    if i<0:
        # [a^-1,b]=a^-1[b,a]a
        z=cmt(H(q)**j,H(p))
        return plus(comm_signed(q,j,p,1),move(z,H(p)))
    if j<0:
        # [a,b^-1]=b^-1[b,a]b
        z=cmt(H(q),H(p))
        return plus(comm_signed(q,1,p,1),move(z,H(q)))
    return comm_pair(p,q)

def factpath(x):
    v=I;terms=[]
    for p,i in factors(x):
        terms.append((v,p,i));v=v*(H(p)**i)
    assert v.g==H(x).g
    return v,terms
@cache
def decompose(a,b):
    a,b=Q(a),Q(b);v,p=factpath(a);w,q=factpath(b)
    z=[(1,replace_comm(H(a),H(b),v,w).d)]
    for x,r,i in p:
        for y,s,j in q:
            h=cmt(H(r)**i,H(s)**j)
            z.append((1,comm_signed(r,i,s,j)))
            z.append((1,move(h,-(x*y))))
    return lin(*z)
@cache
def coc(a,b):
    # H(a)H(b) -> H(ab), charging half of the torus commutator.
    a,b=Q(a),Q(b);A=H(a);B=H(b);C=H(a*b);V=A*B
    c=cmt(A,B)
    # (AB)^2 -> ABB A.
    eq=Eq(V*V,A*B*B*A,plus(decompose(a,b),move(c,B*A)))
    seq=eq >> hh(b).before(A).after(A) >> sandwich(a,b*b) >> hh(a*b).flip()
    return Eq(V,C,lin((Q(1,2),seq.d),(-Q(1,2),move((-C)*V,V))))
def wh(a,b):
    a,b=Q(a),Q(b)
    # W(a) H(b) -> W(a/b).
    # W(1)^-1 H(b) W(1) = H(1/b) (both versions of W(1) agree).
    p=winv(1).flip().after(W(b))>>conjugateW(1,b).after(W(1))>>winv(1).before(W(1/b))
    assert p.x==(-W(1))*H(b)*W(1) and p.y==H(1/b)
    q=winv(1).after(H(b)*(-W(1)))>>winv(1).flip().before((-W(1))*H(b))>>p
    return q.before(H(a)).after(W(1))>>coc(a,1/b).after(W(1))
def ww(a,b):
    # W(a) W(b) -> H(a/b)
    a,b=Q(a),Q(b)
    return wh(a,b).after(W(1)) >> square(1).before(H(a/b))
@cache
def stein(r):
    r=Q(r);s=r-1
    assert s and r
    # Compare L(-1/r)U(s)L(1) along two Gauss decompositions.
    a=add('u',s,1).before(l(-1/r)).after(W(-1)*u(1))
    assert a.x==l(-1/r)*u(s)*l(1)
    assert a.y==u(-r)*H(r)*u(1)
    a=a >> actroot(-H(r),'u',-r,'u',-1/r).before(H(r)).after(u(1))
    a=a >> add('u',-1/r,1).before(H(r))
    b=alt(s).before(l(-1/r)*l(1/s)).after(l(1/s)*l(1))
    # alt(s) goes from W(s) to L U L, start with the L U L form.
    b=b.flip()
    b=b >> (add('l',-1/r,1/s)*same(W(s))*add('l',1/s,1))
    b=b >> actroot(W(s),'l',r/s,'u',-s*r).before(l(1/(r*s))).after(W(s))
    assert b.y==u(r*s)*W(-r*s)*W(s)
    b=b >> (winv(r*s).flip()*winv(s)).before(u(r*s))
    g=W(r*s)*(-W(s))
    b=b >> actroot(-g,'u',r*s,'u',s/r).before(g)
    f=(a.flip() >> b).after((-u(s/r))*H(s))
    assert f.x==H(r)*H(s) and f.y==H(r*s)
    h=coc(r,s)
    # h - f expresses a Steinberg combination by pure central changes.
    return lin((1,h.d),(-1,f.d))

@lru_cache(12000)
def fox(w):
    # Right module convention, w written in ordinary matrix order.
    z=Counter();g=one
    for i in reversed(w):
        h=letters[abs(i)][1]
        if i<0:g=mul(inv(h),g);z[-i,g]-=1
        else:z[i,g]+=1;g=mul(h,g)
    return clean(z)
def evaluate_proof(r):
    z=Counter()
    for (h,v),m in r.items():
        if isinstance(h,int):
            h=cmt(H(h),H(v))
            for k,n in fox(h).items():z[k]+=m*n
        else:
            assert h.g==one
            t=v.g
            for (i,g),n in fox(h).items():
                z[i,mul(g,t)]+=m*n
                z[i,g]-=m*n
    return clean(z)
def verify(p):
    z=lin((1,fox(p.x)),(-1,fox(p.y)),(-1,evaluate_proof(p.d)))
    if z:raise ValueError((len(z),list(z.items())[:3]))
    return len(p.d)

def br(g):
    a,b,c,d=sl(g)
    return (a/c,W,-1/c,d/c) if c else (Q(0),H,a,b/a)
def lift(g):
    a,f,t,b=br(g)
    t=abs(t)
    return u(a)*f(t)*u(b)
def sgn(f,t):
    if t>0:return same(f(t))
    return winv(-t).flip() if f==W else winv(-t).flip().after(-W(1))
def mult(X,Y):
    a,f,t,b=br(X);c,e,v,d=br(Y)
    t=abs(t);v=abs(v);z=b+c
    p=add('u',b,c).before(u(a)*f(t)).after(e(v)*u(d))
    if f==H:
        mid=actroot(H(t),'u',z,'u',t*t*z).after(H(t)*e(v))
        mid=mid >> coc(t,v).after(I if e==H else W(1)).before(u(t*t*z))
        A,E,T,B=t*t*z,e,t*v,Q(0)
    elif e==H:
        mid=actroot(-H(v),'u',z,'u',z/(v*v)).before(W(t)*H(v))
        mid=mid >> wh(t,v).after(u(z/(v*v)))
        A,E,T,B=Q(0),W,t/v,z/(v*v)
    elif z==0:
        mid=ww(t,v)
        A,E,T,B=Q(0),H,t/v,Q(0)
    else:
        mid=alt(z).flip().before(W(t)*l(1/z)).after(l(1/z)*W(v))
        mid=mid >> (actroot(W(t),'l',1/z,'u',-t*t/z).after(W(t))*same(W(z))*actroot(-W(v),'l',1/z,'u',-v*v/z).before(W(v)))
        fix=ww(t,z).after(W(v)) >> coc(t/z,v).after(W(1))
        mid=mid >> fix.before(u(-t*t/z)).after(u(-v*v/z))
        A,E,T,B=-t*t/z,W,t*v/z,-v*v/z
    p=p >> mid.before(u(a)).after(u(d))
    p=p >> (add('u',a,A)*sgn(E,T)*add('u',B,d))
    if E==H:
        p=p >> actroot(-H(abs(T)),'u',a+A,'u',(a+A)/(T*T)).before(H(abs(T))).after(u(B+d))
        p=p >> add('u',(a+A)/(T*T),B+d).before(H(abs(T)))
    assert p.x==lift(X)*lift(Y)
    assert p.y==lift(mul(X,Y)),('wrong canonical',p.y,lift(mul(X,Y)),br(mul(X,Y)))
    return p
def core_to_lift(i):
    g=core(abs(i));t=lift(g.g)
    if i>0:return Eq(g,t)
    # Opposite of the positive discrepancy, transported to the inverse.
    q=Eq(g,t).inverse()
    if q.y==lift(inv(g.g)):return q
    a,f,x,b=br(g.g)
    assert f==W
    return q >> winv(abs(x)).flip().before(u(-b)).after(u(-a))
def polygon():
    out=same(I)
    for i in reversed(surface):
        p=core_to_lift(i)
        out=(p*out) >> mult(p.y.g,out.y.g)
    assert out.y==I and out.x.g==one
    return out

stein_list=[
(1,3,-454,319),(1,13,9,29),(1,23,25,11),(1,233,38,29),
(2,11,14,11),(2,29,38,29),(3,11,505,319),(3,26,1,1),(3,29,67,29),
(4,13,20,29),(4,27,23,11),(6,29,-3,1),(9,242,5,29),(11,23,36,11),
(11,29,-3,1),(13,29,1,1),(64,233,10,29),(64,297,19,29),(116,233,-49,29)]
def derive():
    v=polygon()
    print('surface',len(v.d),'tokens',len(letters)-1,'initial',verify(v),flush=True)
    score=[(1,v.d)]
    for i,j,n,k in stein_list:
        r=Q(i,j)
        z=stein(r)
        assert not evaluate_proof(z)
        score.append((-Q(n,k),z))
    c=lin(*score)
    left={k:m for k,m in c.items() if isinstance(k[0],int)}
    print('left',left,flush=True)
    assert not left
    assert verify(Eq(v.x,v.y,c))==len(c)
    return v.x,c
def serialize():
    v,coeff=derive()
    short={};cluster=Counter()
    for (r,w),m in coeff.items():
        g=w.g
        cluster[r,g]+=m
        if g not in short or len(w)<len(short[g]):short[g]=w
    cluster=clean(cluster)
    assert evaluate_proof({(r,short[g]):m for (r,g),m in cluster.items()})==fox(v)
    cycles=sorted({r for r,g in cluster})
    words=sorted({short[g] for r,g in cluster})
    A={r:i for i,r in enumerate(cycles)}
    B={w:i for i,w in enumerate(words)}
    rows=sorted((A[r],B[short[g]],str(m)) for (r,g),m in cluster.items())
    print('macro letters',len(letters)-1,'cycles',len(A),'translations',len(B),'changes',len(rows))
    return dict(names=[key for key,g in letters[1:]],target=v,cycles=cycles,shifts=words,terms=rows,steinberg=stein_list)
if __name__=="__main__":
    d=serialize()
    p=Path("changes.json")
    b=json.dumps(d,separators=(',',':'),sort_keys=True).encode()
    if p.exists():assert b==p.read_bytes()
    else:p.write_bytes(b)
    print('length',len(b))
