"""Norm-one labels, valuation pivots and changes of frame at degree four.
All linear algebra is rational. Fields index actual polynomials, never
the coefficients of the symbol space. No external algebra libraries.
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
    def polynomial(self,roots):
        v=[1]
        for a in roots:
            v=[self.sub(x,self.mul[y][a]) for x,y in zip([0]+v,v+[0])]
        return v
    def factor(self,f):
        while f and not f[-1]:f.pop()
        assert f
        m=Counter()
        for a in self.el:
            while len(f)>1:
                b=0;t=[]
                for c in f[::-1]:
                    b=self.sum[c][self.mul[b][a]]
                    t.append(b)
                if b:break
                f=t[-2::-1];m[a]+=1
        return m if len(f)==1 else None
    def basis(self):
        points=((0,)+self.rep if self.odd else self.rep)
        return list(product(points,self.rep))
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


def labels(F):
    # A tuple encodes the zeros of the rational function, listed with
    # multiplicity. Poles are conjugate zeros. Exclude cancellation.
    star=F.star;odd=F.odd
    result={}
    counts=Counter()
    for d in range(1,5):
        for v in tuples(F.all,d):
            vb=tuple(sorted(star[i] for i in v))
            if set(v)&set(vb) or v>vb:continue
            u=Counter({a:v.count(a)-vb.count(a) for a in F.rep})
            u={a:b for a,b in u.items() if b}
            N,D=F.polynomial(v),F.polynomial(vb)
            for s in ([1,-1] if odd and d<4 else [1]):
                x=1 if s==1 else F.neg[1]
                for t in v:x=F.mm[x][F.value[t]]
                if x==1:
                    counts['forbidden']+=1;continue
                h=F.factor([(F.sub if s==1 else lambda x,y:F.sum[x][y])(a,b) for a,b in zip(D,N)])
                if h is None:
                    counts['nonsplit']+=1;continue
                row={a:2*h[a]-abs(u.get(a,0)) for a in F.rep}
                if odd:row[0]=h[0]
                assert all(h[a]==h[star[a]] for a in F.all)
                assert not (h[1] or h[star[1]])
                col={(a,b):k*j for a,k in row.items() for b,j in u.items() if k*j}
                support=set(u)|{a for a,y in row.items() if y and a}
                assert len(support)<=5
                counts['max_atoms']=max(counts['max_atoms'],len(support))
                counts['deg'+str(d)]+=1
                result[s,v]=col,F.endpoint(x)
    return result,dict(counts)


def build(F,all_rows):
    def lookup(s,*v):
        key=tuple(sorted(v));bar=tuple(sorted(F.star[i] for i in v))
        j=1 if key<bar else -1
        return {(s,min(key,bar)):j}
    def total(lift,k):
        v={}
        for i,j in lift.items():add(v,all_rows[i][k],j)
        return v
    units={}
    for a in F.rep:
        units[a,a]=add({},lookup(1,a),-2)
        if F.odd:
            units[0,a]=add(add({},lookup(-1,a),2),lookup(1,a),-2)
        for b in F.rep:
            if a==b:continue
            u=add({},lookup(-1 if F.odd else 1,a),2)
            add(u,lookup(1,a,b),-1)
            add(u,lookup(1,a,F.star[b]),-1)
            units[b,a]=u
    for i,v in units.items():assert total(v,0)=={i:2}
    piv=sorted({t for u in units.values() for t in u})
    assert len(piv)==len(F.basis())
    remainders={}
    for t,(col,res) in all_rows.items():
        u={t:2}
        for i,j in col.items():add(u,units[i],-j)
        assert not total(u,0)
        if t in piv:
            assert not u
        else:
            assert u[t]==2
            remainders[t]=total(u,1)
    return piv,remainders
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


def frames(F):
    # Ordered five-tuples normalized to infinity, zero, one, u, v at both
    # endpoints. e records the ratio of the two differences.
    M=F.mm;inv=F.inv;sub=F.sub;div=F.div
    group=range(2,F.q)
    good=collections=0
    graph=set();sites=set()
    for u,v in product(group,repeat=2):
        if u==v:continue
        for U,V in product(group,repeat=2):
            if U==V or u==U or v==V:continue
            x=div(U,u); y=div(sub(1,u),sub(1,U))
            c=div(sub(1,V),sub(1,v)); d=div(v,V)
            if M[x][d]==1 or M[c][y]==1 or M[M[x][d]][M[c][y]]==1:continue
            good+=1
            r,s=F.high((x,y,c,d))
            if not r:continue
            collections+=1;sites.add(r)
            e=div(sub(U,V),sub(u,v))
            for z in [(inv[x],M[x][y],M[c][d],inv[d]),(inv[x],M[x][y],div(e,x),M[x][d])]:
                w,l=F.high(z)
                if not w:graph.add((r,r,0))
                elif w==r:
                    if l==s:graph.add((r,r,0))
                else:graph.add((min(r,w),max(r,w),s*l))
    return sorted(graph),sites,good,collections


def eliminate(edges,sites):
    # A sign and one root per connected component are enough.
    # Return independent original equations plus the free components.
    rows=sorted(sites)
    root={x:(x,1) for x in rows}
    dead=set()
    def chase(x):
        t,s=root[x]
        if t==x:return t,s
        q,h=chase(t)
        root[x]=(q,s*h)
        return q,s*h
    chosen=[]
    for a,b,j in edges:
        t,s=chase(a);q,h=chase(b)
        if t==q:
            if s+j*h and t not in dead:
                chosen.append({a:1} if a==b else {a:1,b:j})
                dead.add(t)
        else:
            assert j and a!=b
            if t not in dead or q not in dead:
                chosen.append({a:1,b:j})
            if q>t:t,q=q,t
            root[t]=(q,-j*h*s)
            if t in dead:dead.add(q)
    free={chase(a)[0] for a in rows}-dead
    assert len(chosen)+len(free)==len(rows)
    return rows,chosen,free


def independent(columns):
    piv={}
    data=[]
    for v in columns:
        w=dict(v)
        while w:
            k=min(w)
            if k not in piv:
                data.append(v)
                piv[k]=w
                break
            a=w[k];b=piv[k][k]
            w=add({i:b*x for i,x in w.items()},piv[k],-a)
    return data


def run(folder,review):
    n=0
    for q in (4,5,7,8,11,13,16,17,19):
        F=Field(q)
        all_rows,cs=labels(F)
        piv,rest=build(F,all_rows)
        independent_end=independent(rest.values())
        squares=[v for (s,r),v in rest.items() if s==1 and len(r)==2 and r[0]==r[1]]
        piv2=independent(squares)
        g,sites,total,heavy=frames(F)
        rr,basis,free=eliminate(g,sites)
        anchors=[(a,a,0) for a in rr if a[0]==a[1] and a[2]==a[3]]
        _,final,obstruction=eliminate(sorted(g+anchors),sites)
        assert not obstruction
        def verify(tag,rows,cols,target,limit=56):
            nonlocal n
            if not cols:
                assert target==0
                return
            if len(cols)>limit:
                r,w=shrink(cols,limit)
                rows=sorted(set().union(*w))
            else:
                r,w=0,cols
            assert w
            cert=proof("q"+str(q)+"-"+tag,"rank",dict(matrix=matrix(rows,w)),folder,review)
            assert r+cert["replay"]["rank"]==target
            n+=1
        verify('pivot',F.basis(),[all_rows[i][0] for i in piv],len(piv),90)
        verify('endpoint',F.end,independent_end,len(independent_end))
        verify('square',F.end,squares,len(piv2))
        verify('frame',rr,basis,len(rr)-len(free))
        if free:verify('anchored',rr,final,len(rr))
        assert len(piv2)==(len(F.rep)//2 if F.odd else len(F.rep))
        assert len(independent_end)==(0 if q==5 else len(F.rep))
        print(q,len(all_rows),len(piv),len(independent_end),len(squares),len(piv2),len(rr),len(free),total,heavy,len(g),len(anchors),len(obstruction),cs,flush=True)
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
