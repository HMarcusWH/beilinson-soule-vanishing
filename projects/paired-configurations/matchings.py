"""Signed pentad matchings and the quartic common-pole relations.
All ranks use rational coefficients. Field elements index columns.
"""
from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from itertools import product,combinations
from math import comb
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


from itertools import combinations_with_replacement as tuples

class Field:
    binary={4:0b111,8:0b1011,16:0b10011,32:0b100101}
    def __init__(self,q):
        self.q,self.el,self.odd=q,range(q),q%2
        if self.odd:
            self.neg=[(-a)%q for a in range(q)]
            self.sum=[[(a+b)%q for b in self.el] for a in self.el]
            self.mul=[[(a*b)%q for b in self.el] for a in self.el]
        else:
            self.neg=list(self.el)
            self.sum=[[a^b for b in self.el] for a in self.el]
            def times(a,b):
                c=0
                while b:
                    if b%2:c^=a
                    a*=2
                    if a>=q:a^=self.binary[q]
                    b//=2
                return c
            self.mul=[[times(a,b) for b in self.el] for a in self.el]
        self.inv=[0]+[self.mul[a].index(1) for a in range(1,q)]
        self.star=[self.neg[a] if self.odd else a^1 for a in self.el]
        exc={0,1,self.star[1]}
        self.all=tuple(a for a in self.el if a not in exc and self.star[a]!=a)
        self.rep=tuple(a for a in self.all if a<self.star[a])
        self.end=tuple(a for a in range(2,q) if a<self.inv[a])
        self.value={a:self.div(self.sub(1,a),self.sub(1,self.star[a])) for a in self.all}
        self.mm=self.mul
        assert len(set(self.value.values()))==2*len(self.end)==2*len(self.rep)
        assert all(self.value[self.star[a]]==self.inv[self.value[a]] for a in self.all)
    def sub(self,a,b):return self.sum[a][self.neg[b]]
    def div(self,a,b):
        assert b
        return self.mul[a][self.inv[b]]
    def endpoint(self,a):
        if self.inv[a]==a:return {}
        if self.inv[a]>a:return {a:1}
        return {self.inv[a]:-1}
    def high(self,x):
        if 1 in x or self.neg[1] in x or any(self.inv[t] in x for t in x):
            return None,0
        y,z=tuple(sorted(x)),tuple(sorted(self.inv[t] for t in x))
        assert y!=z
        return (y,1) if y<z else (z,-1)


def add(v,w,c=1):
    for i,x in w.items():
        v[i]=v.get(i,0)+c*x
        if not v[i]:del v[i]
    return v


from math import gcd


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



from itertools import permutations
from functools import lru_cache

s5=list(permutations(range(5)))
s4=list(permutations(range(4)))

def compose(g,h):
    return tuple(g[i] for i in h)

def remove(a,i):
    return a[:i]+a[i+1:]

def identity(n):
    return tuple(range(n))

def parity(a):
    return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])

def typename(a):
    unseen=set(range(len(a)))
    t=[]
    while unseen:
        x=unseen.pop()
        j=a[x]
        length=1
        while j!=x:
            unseen.remove(j);j=a[j]
            length+=1
        t.append(length)
    return "".join(str(i) for i in sorted(t))

@lru_cache(None)
def on_partitions(h):
    # The three unordered splittings into two pairs give the same
    # S3-quotient of S4 as the anharmonic action on the cross ratio.
    def key(a,b):
        return a+b-1 if a*b==0 else sum({1,2,3}-{a,b})-1
    return tuple(key(h[0],h[i]) for i in (1,2,3))

def relabel(pairs):
    return tuple(map(pairs.index,range(len(pairs))))

@lru_cache(None)
def deletion(a,b):
    # Ordered four-tuples. Relabel to a=(0,1,2,4) and ensure the
    # second tuple omits 4. Simultaneous permutations keep their sign.
    i,=set(range(5))-set(a)
    j,=set(range(5))-set(b)
    if i==j:return None,0
    k=a.index(j)
    h=remove(identity(4),k)+(k,)
    t=compose(a,h)
    g=relabel(t[:3]+(i,j))
    assert compose(g,t)==(0,1,2,4)
    d=compose(g,compose(b,h))
    return typename(on_partitions(d)),parity(g)*parity(h)

def matching(check):
    good=[remove(p,4) for p in s5]
    generators=[(1,0,2,3,4),(1,2,3,4,0)]
    facegens=[(1,0,2,3),(1,2,3,0)]
    double=[(1,0,3,2),(2,3,0,1)]
    sizes=Counter()
    for a,b in product(good,repeat=2):
        t,c=deletion(a,b)
        sizes[t]+=1
        for g in generators:
            assert deletion(compose(g,a),compose(g,b))==(t,c*parity(g))
        for g in facegens:
            assert deletion(compose(a,g),compose(b,g))==(t,c*parity(g))
        for h in double:
            assert deletion(compose(a,h),b)==(t,c)
            assert deletion(a,compose(b,h))==(t,c)
    print("ordered four-mark pairs",len(good)**2,sorted((str(k),v) for k,v in sizes.items()))
    rows=["111","3","12"]
    result={};frequencies=Counter()
    for g in s5:
        col=Counter()
        for i in range(5):
            k,c=deletion(remove(identity(5),i),remove(g,i))
            if k is None:
                assert g[i]==i
                continue
            assert c*(-1)**i==-1
            turn=tuple(g[i] if j==i else i if j==g[i] else j for j in g)
            if parity(g)==-1:
                assert k==("111" if compose(turn,turn)==identity(5) else "3")
            col[k]+=c*(-1)**i
        t=typename(g)
        assert col==result.setdefault(t,dict(col))
        frequencies[t]+=1
    for t,col in sorted(result.items()):
        print(t,frequencies[t],[col.get(r,0) for r in rows])
    assert len(result)==7
    odd=[result[t] for t in ("1112","14","23")]
    assert odd==[{"111":-2},{"3":-4},{"111":-3,"3":-2}]
    assert not add(add({k:3*v for k,v in odd[0].items()},odd[1]),odd[2],-2)
    assert sum((3,1,-2))==2
    check("odd",rows[:2],odd,2)
    check("odd-and-first",rows[:2]+["first"],[dict(v,first=1) for v in odd],3)
    check("all",rows,list(result.values()),3)
    check("all-and-difference",rows+["diff"],
          [dict(v,diff=1-(-1)**(5-len(t))) for t,v in result.items()],4)


class Extension(Field):
    # F_7[i] with i^2=-1, a+b*i stored as a+7*b.
    def __init__(self):
        Q=range(49)
        self.el=Q;self.q=49
        self.sum=[[(a%7+b%7)%7+7*((a//7+b//7)%7) for a in Q] for b in Q]
        self.neg=[s.index(0) for s in self.sum]
        self.mul=[[(a*b-(a//7)*(b//7))%7+7*((a*(b//7)+b*(a//7))%7)
                   for a in Q] for b in Q]
        self.inv=[0]+[self.mul[a].index(1) for a in range(1,49)]
        self.mm=self.mul

def extended(F,x,y,c,d,t):
    sub,div,M,inv=F.sub,F.div,F.mul,F.inv
    a,b,h,k=div(x,t),div(inv[y],t),div(c,t),div(inv[d],t)
    u=div(sub(1,b),sub(a,b));U=M[a][u]
    v=div(sub(1,h),sub(k,h));V=M[k][v]
    if u==v or U==V:return
    if u==U or v==V or {0,1}.intersection((u,v,U,V)):return
    assert M[a][inv[k]]!=1 and M[b][inv[h]]!=1 and M[a][h]!=M[b][k]
    e=div(sub(U,V),sub(u,v))
    assert M[a][h]!=e and M[b][k]!=e
    z=M[t][e]
    target,sign=F.high((x,y,c,d))
    assert target and sign==1
    row={target:1}
    for l,g in [((a,inv[b],h,inv[k]),-1),((x,c,inv[t],inv[z]),-1),
                ((inv[y],inv[d],inv[t],inv[z]),1)]:
        w,s=F.high(l)
        if s:add(row,{w:s},g)
    return (u,v,U,V),row


def lift_seven(check):
    goal=(2,2,2,3)
    coords,w=extended(Extension(),*goal,7)
    assert w=={goal:1} and coords==(23,39,27,11)
    print("q 7 to 49",coords,"pole i",w)
    check("seven-lift",[goal],[w],1)


def basis(rows):
    piv={}
    data=[]
    for v in rows:
        w=dict(v)
        while w:
            k=min(w)
            if k not in piv:
                data.append(v)
                piv[k]=primitive(w)
                break
            a=w[k];b=piv[k][k]
            w=add({i:b*x for i,x in w.items()},piv[k],-a)
            if w and max(abs(x) for x in w.values())>2**32:w=primitive(w)
    return data

def field_relations(F,check):
    M=F.mul
    div=F.div
    sub=F.sub
    inv=F.inv
    nt=range(2,F.q)
    allsites=set()
    for x,y,c,d in tuples(nt,4):
        if M[M[x][y]][M[c][d]]==1:continue
        w,i=F.high((x,y,c,d))
        if i:allsites.add(w)
    ordered=sorted(allsites)
    index={x:i for i,x in enumerate(ordered)}
    @lru_cache(None)
    def edge(a,b):
        x,y=a;c,d=b
        assert M[x][y]!=M[c][d]
        v,s=F.high((x,y,inv[c],inv[d]))
        return {index[v]:s} if s else {}
    @lru_cache(None)
    def scale(p,t):
        x,y=p
        return tuple(sorted((M[t][x],M[t][y])))
    S=set()
    H=set()
    N=set()
    seq=0
    count=0
    diag=set()
    def insert(k,row):
        if row:k.add(tuple(sorted(primitive(row).items())))
    for u,v in permutations(nt,2):
        for U,V in permutations(nt,2):
            if u==U or v==V:continue
            x=div(U,u); y=div(sub(1,u),sub(1,U))
            c=div(sub(1,V),sub(1,v)); d=div(v,V)
            if M[x][d]==1 or M[c][y]==1 or M[M[x][d]][M[c][y]]==1:continue
            count+=1
            r,s=F.high((x,y,c,d))
            if s:diag.add(r)
            e=div(sub(U,V),sub(u,v))
            A=tuple(sorted((x,c)));B=tuple(sorted((inv[y],inv[d])))
            C=tuple(sorted((1,e)))
            source=edge(A,B)
            assert source==({index[r]:s} if s else {})
            for z in [(inv[x],M[x][y],M[c][d],inv[d]),(inv[x],M[x][y],div(e,x),M[x][d])]:
                w,l=F.high(z)
                insert(S,add(dict(source),{index[w]:l} if l else {}))
            a,h=A;b,k=B
            p=sub(M[b][k],M[a][h]);d0=sub(F.sum[b][k],F.sum[a][h])
            q=sub(M[M[a][h]][F.sum[b][k]],M[M[b][k]][F.sum[a][h]])
            assert sub(M[d0][e],M[p][F.sum[1][e]])==q
            for t in range(1,F.q):
                a0,b0,c0=scale(A,t),scale(B,t),scale(C,t)
                row=add(dict(source),edge(a0,b0),-1)
                add(row,edge(a0,c0))
                add(row,edge(b0,c0),-1)
                insert(H,row)
                if F.neg[1]==t:insert(N,row)
                seq+=1
    assert seq==count*(F.q-1)
    pairs=[{i:1} for i,(a,b,c,d) in enumerate(ordered) if a==b and c==d]
    v1=basis(dict(i) for i in sorted(S,key=lambda j:(len(j),j)))
    v2=basis(dict(i) for i in sorted(H,key=lambda j:(len(j),j)))
    total=basis(v1+v2)
    last=basis(total+pairs)
    print("q",F.q,"sites",len(allsites),"arising",len(diag),"matched",count,"pole tests",seq,
          "ranks",len(v1),len(v2),len(total),len(last),"signed pole",len(N),
          "unseen",len(allsites-diag),flush=True)
    for k,b in zip(("frame","pole","together","square"),(v1,v2,total,last)):
        if b:check(str(F.q)+"-"+k,range(len(allsites)),b,len(b))
    fix=[]
    if F.q==7:
        fix=[{index[(2,2,2,3)]:1}]
        assert len(basis(last+fix))==len(allsites)
        check("seven-complete",range(len(allsites)),last+fix,len(allsites))
    return len(allsites)-len(last)

def run(folder,review):
    n=0
    def check(tag,rows,cols,target):
        nonlocal n
        if len(cols)>48:
            r,w=shrink(cols,48)
            rows=sorted(set().union(*w))
        else:
            r,w=0,cols
        assert w
        cert=proof(tag,"rank",dict(matrix=matrix(rows,w)),folder,review)
        assert r+cert["replay"]["rank"]==target
        n+=1
    matching(check)
    for q in (4,5,7,8,11,13,16,17):
        left=field_relations(Field(q),check)
        print("   residual",left,flush=True)
        assert left==int(q==7)
    lift_seven(check)
    print(n,"rank certificates",flush=True)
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
