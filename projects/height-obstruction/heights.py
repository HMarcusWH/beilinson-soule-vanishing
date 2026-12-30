"""Rational lifts of marked configurations and the height correspondence.
Run without optimization. All arithmetic here uses integers.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction
from copy import deepcopy
from itertools import permutations
from math import prod,gcd,lcm,comb
from pathlib import Path
from unittest.mock import patch
import os,json,sys
if not __debug__:
    raise RuntimeError("Run without -O")

def matrix(rows,cols):
    index={x:i for i,x in enumerate(rows)}
    return dict(rows=len(rows),columns=len(cols),entries=sorted(
        [[index[x],j,str(v)] for j,y in enumerate(cols) for x,v in y.items() if v]))


def receipt(task,op,prior):
    if prior is not None:
        cert=prior["certificate"]
    else:
        ans=getattr(L,"linear_"+op)(**task,detail=True)
        assert ans["verified"]
        cert=ans["certificate"]
    with patch.dict(os.environ,ENCABULATOR_NATIVE="",ENCABULATOR_LINEAR=""):
        replay=L.linear_check(certificate=cert,**task)
        assert replay["verified"] and replay["checker"]=="python"
        bad=deepcopy(task)
        key="J" if op=="gap" else "matrix"
        if bad[key]["entries"]:
            bad[key]["entries"][0][-1]=str(-int(bad[key]["entries"][0][-1]))
        else:
            bad[key]["entries"].append([0,0,"1"])
        try:
            L.linear_check(**bad,certificate=cert)
        except ToolFailure as e:
            assert e.code==Code.REJECTED
        else:
            raise AssertionError("altered matrix accepted")
    return dict(certificate=cert,task=task,replay=replay["replay"])



def proof(tag,op,task,folder,review):
    path=folder/(tag+"-"+op+".json")
    prior=json.loads(path.read_bytes()) if review else None
    r=receipt(task,op,prior)
    blob=json.dumps(r,sort_keys=True,separators=(",",":")).encode()
    if review:
        assert path.read_bytes()==blob
    else:
        path.write_bytes(blob)
    return r



def primitive(v):
    if not v:return v
    d=gcd(*v.values())
    if v[min(v)]<0:d=-d
    if d!=1:return {i:x//d for i,x in v.items()}
    return v

def shrink(columns,leave=42):
    # Right and left indices are never renumbered during elimination.
    vv=[primitive(dict(c)) for c in columns if c]
    active=set(range(len(vv)))
    cols={}
    for i,v in enumerate(vv):
        for j in v:cols.setdefault(j,set()).add(i)
    order=[set() for _ in range(max(map(len,vv))+1)]
    for i,v in enumerate(vv):order[len(v)].add(i)
    def score(i):
        j=min(vv[i],key=lambda j:(len(cols[j]),abs(vv[i][j]),j))
        return len(cols[j]),abs(vv[i][j]),i,j
    rank=0
    while len(active)>leave and sum(bool(c) for c in cols.values())>leave:
        l=next(t for t,x in enumerate(order) if x)
        # Minimise the number of modifications, then prefer small pivots.
        _,_,i,j=min(score(i) for i in sorted(order[l])[:20])
        v=vv[i];a=v[j]
        active.remove(i);order[l].remove(i)
        for k in v:cols[k].remove(i)
        for h in sorted(cols[j]):
            u=vv[h]
            for k in u:cols[k].remove(h)
            order[len(u)].remove(h)
            b=u[j]
            w={k:x*a for k,x in u.items()}
            for k,x in v.items():
                q=w.get(k,0)-b*x
                if q:w[k]=q
                else:w.pop(k,None)
            assert j not in w
            vv[h]=primitive(w)
            if w:
                while len(order)<=len(w):order.append(set())
                order[len(w)].add(h)
                for k in w:cols[k].add(h)
            else:active.remove(h)
        assert not cols[j]
        rank+=1
    return rank,[vv[i] for i in sorted(active)]


# Monomials in u,v,1-u,1-v,u-v. Initial component is a sign.
class M(tuple):
    def __mul__(self,y):
        return M([self[0]*y[0]]+[x+z for x,z in zip(self[1:],y[1:])])
    def inv(self):
        return M([self[0]]+[-x for x in self[1:]])
    def __truediv__(self,y):
        return self*y.inv()
    def __neg__(self):
        return M([-self[0]]+list(self[1:]))
    def __pow__(self,n):
        return M([self[0] if n%2 else 1]+[x*n for x in self[1:]])
ONE=M((1,0,0,0,0,0))
U,V,C,D,W=[M([1]+[int(i==j) for j in range(5)]) for i in range(5)]
EE=list(combinations(range(6),2))
P=sorted({tuple(sorted(EE.index(tuple(sorted(p[k:k+2]))) for k in range(0,6,2))) for p in permutations(range(6))})
assert len(P)==15
def cr(p,z,t):
    def sub(i,j):
        if i==0 or j==0:return ONE if i==0 else -ONE
        if i<j:return -sub(j,i)
        return {(2,1):ONE,(3,1):U,(4,1):V,(3,2):-C,(4,2):-D,(4,3):-W}[i,j]
    a,b,c=p[:3]
    if t<2:
        i,j=(b,c) if t==0 else (c,b)
        return sub(z,i)*sub(j,a)/sub(z,a)/sub(j,i)
    x,y=p[3:];return sub(x,y)*sub(c,a)*sub(b,a)/sub(x,a)/sub(y,a)/sub(c,b)
def frame(p):
    return [cr(p,p[3],0),cr(p,p[4],0),cr(p,p[3],1),cr(p,p[4],1),cr(p,p[3],2)]
def dvars(g,t):
    pi=[1,3,2,4,0] if t==4 else [1,3,4,0,2]
    h=[g[i] for i in pi]
    a,d,b,c,e=[x/y for x,y in zip(frame(h),frame(g))]
    return a,c,b,d,e

def column(g,t):
    a,c,b,d,e=dvars(g,t)
    if t==4:assert a*e==d**2
    else:
        assert e*b*d==-a*c**3
        u,v,C0,_,w=frame(g)
        r=v/u;s=w/u
        assert [x*w for x in (a,c,b,d,ONE,e)]==[-r,u,u/C0,-C0,u*s,-u*r/s]
    x=(a,c,a*c*b/e,a*c*d/e,b*d/e,b*d)
    K=a*c*b*d/e
    assert prod(x,start=ONE)==K**3
    labels=tuple(x[i]*x[j]/K for i,j in EE)
    assert all(v!=ONE and v!=-ONE for v in labels)
    assert all(prod((labels[i] for i in p),start=ONE)==ONE for p in P)
    orig=[]
    def triangle(x,y,sign):
        row=[y,x.inv(),x/y]
        orig.extend(row if sign==1 else [i.inv() for i in row])
    triangle(a,b,1)
    triangle(d,c,-1)
    triangle(d/a,e/a,1)
    triangle(b*d/(a*c),e/(a*c),-1)
    triangle(b/c,e/c,1)
    assert sorted(orig)==sorted(labels)
    return labels

def sign(g):return (-1)**sum(x>y for i,x in enumerate(g) for y in g[i+1:])

def cells():
    for t in (4,23):
        four={}
        for g in permutations(range(5)):
            col=column(g,t)
            pos=tuple(sorted(col));neg=tuple(sorted(x.inv() for x in col))
            assert pos!=neg
            k=min(pos,neg);s=1 if pos==k else -1
            if k not in four:four[k]=[g,col,sign(g),s,0]
            key=four[k]
            assert sign(g)*s==key[2]*key[3]
            key[4]+=1
        assert len(four)==(15 if t==4 else 10)
        for g,col,h,_,n in four.values():
            assert n==(8 if t==4 else 12)
            yield t,h*n*(1 if t==4 else -2),g,col

def split_labels():
    # The first fifteen symbols are the oriented cyclic ratios on the five faces.
    anchors=[(U*D/(V*C),-W/(V*C)),(D/C,-W/C),(V/U,W/U),(V,D),(U,C)]
    L=[z for x,y in anchors for z in [x,ONE/y,-y/x]]
    assert len(set(L))==15
    raw=list(cells())
    all_labs=Counter(min(x,x.inv()) for _,_,_,c in raw for x in c)
    assert Counter(all_labs.values())==Counter({1:15,2:15,4:60,6:15})
    lookup={}
    def add(x,i):
        for s in (-1,1):
            for m in (-2,-1,1,2):
                k=x**m
                if s==-1:k=-k
                assert k not in lookup
                lookup[k]=(i,m,s)
    for i,x in enumerate(L):add(x,i)
    out=[]
    for t,h,g,col in raw:
        for x in col:
            if x not in lookup:
                p=min(x,x.inv());add(p,len(L));L.append(p)
        out.append((t,h,g,[lookup[x] for x in col]))
    assert len(L)==75
    # The signs and inverse labels are part of the data.
    tots=Counter()
    for t,h,g,r in out:
        for j,m,s in r:
            if j>=15:assert abs(m)==1 and s==1
            tots[j,abs(m),s]+=h*(1 if m>0 else -1)
    for (j,m,s),v in tots.items():
        if j>=15:assert v==0
        else:assert abs(v)=={(1,1):144,(1,-1):16,(2,1):8}[m,s]
    return L,out

CORE=["01234","01324","02134","12034"]
SAVED=[(10,-13,-7),(10,-2,5),(-8,-15,5),(-9,-14,-2),
       (7,13,-10),(7,1,-4),(-11,14,-4),(-12,15,1),
       (-11,14,-4),(-11,3,8),(-5,15,8),(-6,13,3),
       (12,-15,-1),(12,6,-9),(-2,-14,-9),(-3,-13,6)]
ANCHORS=[7,9,10,12,13]

def equations(records):
    cols=[]
    for _,_,_,row in records:
        for p in P:
            col=Counter()
            for j in p:
                i,n,_=row[j]
                col[i]+=n
            cols.append({i:n for i,n in col.items() if n})
    return cols

def match_label(v):
    assert len(v)==3 and all(abs(x)==1 for x in v.values())
    return tuple(sorted((i+1)*v[i] for i in v))

def label_checks(s):
    v={''.join(map(str,g)):r for r in s for t,h,g,w in [r] if t==23}
    core=[v[g] for g in CORE]
    FULL=equations(core)
    assert len(set().union(*FULL))==39
    A=[c for c in FULL if max(c)<15]
    B=[c for c in FULL if sum(i>=15 for i in c)==1]
    assert len(A)==16 and len({i for c in B for i in c if i>=15 and abs(c[i])==1})==24
    for j in range(4):
        assert Counter(match_label(c) for c in A[4*j:4*j+4])==Counter(tuple(sorted(c)) for c in SAVED[4*j:4*j+4])
    # Recover the normalized input pairs. On orientation reversal of a
    # marked cross ratio the arguments of eta may be interchanged.
    anchors=[(U*D/(V*C),-W/(V*C)),(D/C,-W/C),(V/U,W/U),(V,D),(U,C)]
    def orbit(x,y):
        return {(x,y),(y,x),(ONE/x,-y/x),(-y/x,ONE/x),(ONE/y,-x/y),(-x/y,ONE/y)}
    for j,(_,_,g,w) in enumerate(core):
        x,v,y,d,h=frame(g)
        assert (x,y) in orbit(*anchors[4])
        assert (v/x,h/x) in orbit(*anchors[[2,3,1,0][j]])
    return FULL,A

L0,out=split_labels()
label_checks(out)
v={''.join(map(str,g)):r for r in out for t,h,g,w in [r] if t==23}

def tri(row):
    col=Counter()
    for j in [5,6,9]:
       i,n,_=row[j];col[i]+=n
    return dict(col)

pairs=list(combinations(range(5),2))
def pair(g):
 return tuple(sorted((int(g[4]),int(g[2]))))

def classes():
   seen=set()
   for n in range(1,11):
    for sub in combinations(pairs,n):
        if sub in seen:continue
        fam={tuple(sorted(tuple(sorted((sig[i],sig[j]))) for i,j in sub)) for sig in permutations(range(5))}
        seen.update(fam)
        yield sub,len(fam)
def res(sub):
    active=[r for g,r in v.items() if pair(g) in sub]
    a=[c for c in equations(active) if max(c)<15]
    s=len(set().union(*a))
    r,l=shrink(a,0)
    k=[pair(g) for g in v if pair(g) in sub and shrink(a+[tri(v[g][-1])],0)[0]==r]
    return s,r,k,a
def word(sub):return ' '.join(str(i)+str(j) for i,j in sub)


def orb(x,y):
    return {(x,y),(y,x),(ONE/x,-y/x),(-y/x,ONE/x),(ONE/y,-x/y),(-x/y,ONE/y)}
def faces(u,v,c,d,w):
    return [(u*d/v/c,-w/v/c),(d/c,-w/c),(v/u,w/u),(v,d),(u,c)]
def act(y,f):
    m=prod((x**z for x,z in zip(f,y[1:])),start=ONE)
    return -m if y[0]==-1 else m
def slope(h,t=4):
    a,c,b,d,e=dvars(h,t);f=ONE
    return [x*y for row in [(e,-b*d,a,c),(a*c,-e,b,d),(b*d,-a*c,f,e)]
            for x in row[:2] for y in row[2:]]
def weight(m):
    return sum(a*b for a,b in zip(m[1:],(1,2,2,1,3)))
def axis(P,t):
    # All orderings and every pair of indices, including degenerations of interest.
    for h in permutations(range(5)):
        f=frame(h)
        for i,k in enumerate(faces(*f)):assert k in orb(*faces(U,V,C,D,W)[h[i]])
        assert all(act(a,f)==b for a,b in zip(P,column(h,t)))
        if t==23:
            b=Counter()
            for a in slope(h,t):
                b[weight(a)]+=a[0]
            assert not any(b.values())
            assert all(weight(z)!=0 or z[0]==-1 for z in column(h,t))
def bip(S):
    return any(all(((m>>i)^(m>>j))&1 for i,j in S) for m in range(32))
def classify(put):
    axes=[]
    n=0
    for j,(sub,mult) in enumerate(classes()):
        s,r,k,a=res(sub)
        q=(not bip(sub)) or any(sum(i in p for p in sub)==4 for i in range(5))
        assert len(k)==(len(sub) if q else 0)
        if q:assert (s,r)==(15,10)
        if not q and len(sub)>=4:
            assert s-r==6
            if len(set().union(*map(set,sub)))==5:assert (s,r)==(15,9)
        if q:n+=mult
        T=[tri(v[g][-1]) for g in v if pair(g) in sub]
        # Check the matching rank, then the rank after imposing the triangle products.
        for extension,H in enumerate([a,a+T]):
            R=put(f"graph-{j:02}-{extension}","rank",dict(matrix=matrix(range(15),H)))["replay"]["rank"]
            assert R==shrink(H,0)[0]
            if not extension:assert r==R
            else:assert (R==r)==q
        axes.append([sub,mult,s,r,k])
    assert len(axes)==33 and sum(a[1] for a in axes)==1023
    print("Nonempty graphs",sum(a[1] for a in axes),"forced",n,"classes",len(axes))
    return axes
def four_mixed(put):
    # Distinct unmarked positions for all 45 occurrences, even those agreeing in one column.
    # Sixty shared positions each have three occurrences.
    rows=[];values=L0[15:].copy()
    cnt=Counter()
    for t,h,g,lab in out:
        if t!=4:continue
        row=[]
        for (i,n,s),w in zip(lab,column(g,4)):
            if i>=15:
                j=i-15
                assert s==1 and abs(n)==1
                cnt[j]+=1
            else:
                j=len(values);n=1;values.append(w)
            assert values[j]**n==w
            row.append((j,n,1))
        rows.append((t,h,g,row))
    assert cnt==Counter({i:3 for i in range(60)}) and len(values)==105
    A=equations(rows)
    assert len(A)==225
    for col in A:assert prod((values[k]**n for k,n in col.items()),start=ONE)==ONE
    # r-unit anchors for the 5 free coordinates are available among the 45 extra positions.
    anchors=[next(i for i,v in enumerate(values) if v in (-L0[j],-L0[j].inv())) for j in ANCHORS]
    for j,mat in enumerate([A,A+[{i:1} for i in anchors]]):
        r,b=shrink(mat,leave=42)
        assert len(b)>0
        z=put("mixed-"+str(j),"rank",dict(matrix=matrix(sorted(set().union(*b)),b)))
        assert r+z["replay"]["rank"]==100+5*j
    print("Four-cycles, free unary occurrences: 105 slots, matching rank 100. Anchors",anchors)
    return dict(anchors=anchors,labels=values,configurations=rows)

# Exact operations in Z[u,v]. Keys are exponent pairs.
class B(dict):
    def __init__(self,a=0):
        if isinstance(a,int):a={(0,0):a}
        super().__init__((k,x) for k,x in a.items() if x)
    def __add__(self,q):
        r=Counter(self);r.update(B(q));return B(r)
    __radd__=__add__
    def __neg__(self):return B({k:-x for k,x in self.items()})
    def __sub__(self,q):return self+(-q)
    def __rsub__(self,q):return -self+q
    def __mul__(self,q):
        d=Counter()
        for (a,b),i in self.items():
            for (c,e),j in B(q).items():d[a+c,b+e]+=i*j
        return B(d)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        return prod([self]*n,start=B(1))
    def divide(self,p):
        d=B();a=self
        i,j=max(p)
        while a:
            r,s=max(a);x,y=a[r,s],p[i,j]
            if r<i or s<j or x%y:return None
            b=B({(r-i,s-j):x//y})
            a=a-b*p
            d=d+b
        assert d*p==self
        return d
u=B({(1,0):1});v0=B({(0,1):1})
base=[u,v0,1-u,1-v0,u-v0]
def apply(e):
    return prod((p**m for m,p in zip(e,base)),start=B(1))
def good(m):
    return apply([max(0,-i) for i in m[1:]])-m[0]*apply([max(0,i) for i in m[1:]])
def positive(h):
    A=slope(h)
    shift=[-min(col) for col in zip(*(m[1:] for m in A))]
    ans=Counter()
    for m in A:
        z=tuple(x+y for x,y in zip(m[1:],shift))
        ans[z]+=m[0]
    return {k:x for k,x in ans.items() if x}
def normal(h):
    q=positive(h)
    assert not sum(c*apply(e) for e,c in q.items())
    # Divide by known nonzero endpoint factors only.
    row=[sum(c*e[i]*apply(tuple(x-int(i==j) for j,x in enumerate(e))) for e,c in q.items() if e[i])
          for i in (2,3,4)]
    divs=[]
    assert any(row)
    for k,F in enumerate([good(column(h,4)[1])]+base):
        assert F and max(F)!=(0,0)
        while True:
            nxt=[s.divide(F) for s in row]
            if None in nxt:break
            row=nxt;divs.append(k)
    assert 0 in divs
    return row,divs
def mons(d):return [(i,k-i) for k in range(d+1) for i in range(k+1)]
def flat(row,a=0,b=0):return {(i,x+a,y+b):z for i,r in enumerate(row) for (x,y),z in r.items()}
def target(H,i):return flat([H if h==i else B() for h in range(3)])
def multiples(P,d):
    inds=[(i,x,y) for i,r in enumerate(P) for x,y in mons(d-max(a+b for p in r for a,b in p))]
    return inds,[flat(P[i],x,y) for i,x,y in inds]


def axpy(x,y,a,p):
    z=x.copy()
    for k,j in y.items():
        w=z.get(k,0)+a*j
        if p:w%=p
        if w:z[k]=w
        else:z.pop(k,None)
    return z
def echelon(A,p):
    basis={}
    for i,r in enumerate(A):
        z={k:(x%p if p else Fraction(x)) for k,x in r.items() if not p or x%p}
        t={i:1}
        while z:
            k=max(z);a=z[k]
            if k not in basis:
                b=pow(a,-1,p) if p else 1/a
                basis[k]=(axpy({},z,b,p),axpy({},t,b,p))
                break
            v,w=basis[k]
            z=axpy(z,v,-a,p)
            t=axpy(t,w,-a,p)
    def solve(rhs):
        z=axpy({},rhs,1,p);t={}
        while z:
            k=max(z)
            if k not in basis:return None
            v,w=basis[k];a=z[k]
            z=axpy(z,v,-a,p);t=axpy(t,w,a,p)
        m=1 if p else lcm(*(x.denominator for x in t.values()))
        eq={i:int(m*x) for i,x in t.items()}
        y={}
        for i,j in eq.items():y=axpy(y,A[i],j,0)
        err=axpy(y,rhs,-m,0)
        assert not err or p and all(x%p==0 for x in err.values())
        return m,eq
    return solve,len(basis)
def char_ps(P):
    D=u*(u-1)*v0*(v0-1)*(u-v0)
    for p,d,targ in [(0,6,[u*(u-1)*(u-v0)]),(2,7,[D*(u+v0+1),D*(u*v0+1)]),
                     (5,11,[D*(v0+1)**2*(v0-2)**2*(v0+2)**2])]:
        cols,A=multiples(P,d)
        solve,r=echelon(A,p)
        for t,h in enumerate(targ):
            ans=[solve(target(h,j)) for j in range(3)]
            print("conormal",p,d,t,r,[a[0] if a else None for a in ans],flush=True)
            assert all(ans)
            yield dict(prime=p,degree=d,target=t,terms=cols,rank=r,solutions=ans)

def mu(a,b):return (a*(b%2))^(((a//2)+2*((a%2)^(a//2)))*(b//2))
def rank4(rows):
    g={}
    for r in rows:
        a=list(r)
        for i in range(len(a)):
            x=a[i]
            if not x:continue
            if i not in g:
                g[i]=[mu(mu(x,x),u) for u in a];break
            a=[u^mu(x,w) for u,w in zip(a,g[i])]
    return len(g)
Qconv=[(i,j) for i in range(5) for j in range(i,5)]
def jet(h):
    A=positive(h)
    a=[1,2,2,1,0]
    def coeff(i,j=None):
        z=0
        for m,c in A.items():
            n=m[i] if j is None else m[i]*m[j] if i!=j else comb(m[i],2)
            if (n*c)%2:
                e=sum(u*v for u,v in zip(a,m))-a[i]-(a[j] if j is not None else 0)
                z^=1<<(e%3) if e%3<2 else 3
        return z
    assert all(coeff(i)==0 for i in range(5))
    return [coeff(i,j) for i,j in Qconv]
def qmul(m,n):
    return [mu(m[i],n[j])^(0 if i==j else mu(m[j],n[i])) for i,j in Qconv]
def jets(gs):
    a=[[1,0,1,0,0],[0,1,0,1,0],[1,1,0,0,1]]
    b=[[mu(i,j) for i,j in zip(r,[2,3,3,2,1])] for r in a]
    B=[qmul(i,j) for i in a for j in b]
    R=[jet(g) for g in gs]
    assert rank4(a+b)==5
    assert rank4(R)==rank4(B)==rank4(R+B)==9
    print("Characteristic two: linear rank 5 for the two sets of deviations, common jet rank 9")
    return dict(jets=R,products=B)


def label_m(h):
    x,c,b,d,e=dvars(h,23)
    return (x,c,x*c*b/e,x*c*d/e,b*d/e,b*d),x*c*b*d/e
tw=(0,1,0,0,1,0,0,0,-1,0,0,1,0,0,1)
tree=[(2,4),(3,4),(1,4),(0,3),(0,2),(0,1)]
def twisted(j):
    k=next(k for k in v if pair(k)==tree[j])
    _,_,h,row=v[k]
    w=[tw[i]*n if i<15 else None for i,n,_ in row]
    for p in P:
        if sum(w[i] is None for i in p)==1:
            w[next(i for i in p if w[i] is None)]=-sum(w[i] or 0 for i in p)
    assert None not in w
    roots=[sum(z for ee,z in zip(EE,w) if j in ee) for j in range(6)]
    assert sorted(roots)==[-2]*3+[2]*3
    mask=[int(m==2) for m in roots]
    assert all(mask[i]+mask[j]==1+z for (i,j),z in zip(EE,w))
    X,K=label_m(h)
    A=[(x,m) for x,m in zip(X,mask)]+[(-K/x,1-m) for x,m in zip(X,mask)]
    base_exps=[min(c) for c in zip(*(q[1:] for q,m in A))]
    F=[(q[0],tuple(a-b for a,b in zip(q[1:],base_exps)),m) for q,m in A]
    assert not sum(c*apply(e) for c,e,m in F)
    D=[sum(c*e[i]*apply(tuple(x-int(i==j) for j,x in enumerate(e))) for c,e,m in F if e[i])
          for i in (2,3,4)]+[sum(c*m*apply(e) for c,e,m in F)]
    return k,mask,D
def determinant(R):
    return sum(sign(q)*prod(row[j] for j,row in zip(q,R)) for q in permutations(range(len(R))))
def spread():
    W=[twisted(j) for j in range(6)]
    print([(h,m) for h,m,r in W])
    Phi=(u**2-2*u*v0+v0)*(u*v0-u+v0)*(u*v0-2*v0+1)
    results=[]
    for I in combinations(range(6),4):
        p=determinant([W[j][2] for j in I])
        span=len(set().union(*(set(tree[j]) for j in I)))==5
        assert span==bool(p)
        if not span:continue
        d=p.divide(Phi)
        assert d is not None
        e=[]
        for i,k in enumerate(base):
            n=0
            while d.divide(k) is not None:
                d=d.divide(k);n+=1
            e.append(n)
        assert d in [B(1),B(-1)],d
        results.append([I,d[0,0],e])
    assert len(results)==12
    print("spanning",len(results),results[:2])
    return dict(orderings=[k for k,m,r in W],twists=tw,masks=[m for k,m,r in W],minors=results)

def reorder():
    # Orderings of a 2+3 block differ by inversion and a vertex relabeling.
    for h in permutations(range(5)):
        k=next(k for k in v if pair(k)==pair(h))
        R=column(v[k][2],23)
        S=column(h,23)
        assert len(set(R))==len(set(S))==15
        if set(S)!=set(R):S=tuple(x.inv() for x in S)
        assert set(S)==set(R)
        stars=[{x for ij,x in zip(EE,R) if l in ij} for l in range(6)]
        assert all({x for ij,x in zip(EE,S) if l in ij} in stars for l in range(6))
    # Every mixed edge in a 2+3 block is determined by a wholly marked pair.
    for _,_,g,row in v.values():
        for j,(r,n,s) in enumerate(row):
            if r>=15:assert any(j in p and sum(row[i][0]<15 for i in p)==2 for p in P)
            else:assert abs(n)==s==1
def golden():
    # Determinant factors for the two changes of ordering of a complementary pair.
    F=(u**2-3*u+1)*(u**2+u-1)
    for a,b,c,d,z in [(B(1),u,B(1),1-u,u**2-u+1),(1-u,1-2*u,B(1),1-u,3*u**2-3*u+1)]:
        I=(a*d-c*b-b*d)*(a*d-c*b+b*d)*(a*d+c*b-b*d)
        assert I in [F*z,-F*z]
    # The five face pairs are in a single orbit under the six height symmetries
    # and coordinatewise inversion, in the one-dimensional specialization.
    Z=U
    p=orb(Z,Z**2)|orb(ONE/Z,ONE/(Z**2))
    assert all(r in p for r in faces(Z,Z**2,Z**2,Z,Z**3))


def identity(put,tag,basis,rhs):
    rows=sorted(set().union(*basis,rhs))
    eq=dict(matrix=matrix(rows,basis),rhs=[str(rhs.get(r,0)) for r in rows])
    z=put(tag,"solve",eq)
    return z["replay"]["verdict"]
def eliminate(put):
    x,y=u,v0
    f=(1-y)*(x**2+y);g=(1-x)*(y**2+x)
    h=(x-1)*(x**3+1);j=4*x**3-3*x**2+1
    assert (-4*x**2-5*x-6)*h+(x**3+x**2+x)*j==B(6)
    assert (x**2*y+x**2-2*x*y-x+y)*f+(-x**3+x**2-x*y+y-1)*g==x*h
    for d in (2,3):
        A=[(x**a)*(y**b)*e for e in [f,g] for a,b in mons(d)]
        assert identity(put,"eliminant-"+str(d),A,x*h)==("solution" if d==3 else "inconsistent")
    for d in (1,2):
        A=[(x**a)*e for e in [h,j] for a in range(d+1+(e==j))]
        assert identity(put,"bezout-"+str(d),A,B(6))==("solution" if d==2 else "inconsistent")
def arithmetic(put):
    gs=[g for t,_,g,_ in out if t==4]
    data=[normal(h) for h in gs]
    R=[r for r,l in data]
    assert all(l==[0] for _,l in data)
    assert [max(a+b for p in r for a,b in p) for r in R]==[4]*12+[3]*3
    # In characteristic five, excluded edge values already force all three factors to be units.
    tests=[good(column(h,4)[1]) for h in gs]
    for f in [v0-2,2*v0-1,v0+1]:assert f in tests or -f in tests
    keys,Q=multiples(R,6)
    rows=sorted(set().union(*Q))
    assert len(keys)==102
    r=put("conormal","rank",dict(matrix=matrix(rows,Q)))["replay"]["rank"]
    assert r==72
    for j in range(3):
        z=identity(put,f"linear-{j}",Q,target(u*(u-1)*(u-v0),j))
        assert z=="solution"
    assert identity(put,"control",Q,target(B(1),0))=="inconsistent"
    certs=list(char_ps(R))
    assert [a[0] for a in certs[0]["solutions"]]==[80,80,20]
    return dict(orderings=gs,derivatives=[[[[a,b,i] for (a,b),i in sorted(f.items())] for f in row] for row in R],
                polynomials=certs,quadratic=jets(gs))
def run(folder,review):
    n=0
    def put(tag,op,task):
        nonlocal n
        n+=1
        return proof(tag,op,task,folder,review)
    for t in (4,23):axis(column(tuple(range(5)),t),t)
    reorder();golden();tests=spread()
    eliminate(put)
    a=classify(put)
    b=four_mixed(put)
    c=arithmetic(put)
    raw=json.dumps(dict(graphs=a,mixed=b,tests=c,tree=tests),sort_keys=True,separators=(",",":")).encode()
    file=folder/"incidence.json"
    if review:assert file.read_bytes()==raw
    else:file.write_bytes(raw)
    print(n,"certificates, 24 source ranges checked separately")
if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path,required=True)
    p.add_argument("--engine",type=Path,required=True)
    p.add_argument("--native",type=Path)
    p.add_argument("--replay",action="store_true")
    args=p.parse_args()
    sys.path.insert(0,str(args.engine.resolve()/"companions"/"mcp"/"src"))
    from encabulator_mcp import linear as L
    from encabulator_mcp.failures import ToolFailure,Code
    if args.replay:
        os.environ.update(ENCABULATOR_LINEAR="",ENCABULATOR_NATIVE="")
    else:
        if args.native:
            os.environ["ENCABULATOR_NATIVE"]=str(args.native.resolve(strict=True))
        args.out.mkdir()
    run(args.out,args.replay)
