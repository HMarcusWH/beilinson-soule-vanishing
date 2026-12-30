"""Six projective entries, their fifteen products and the marked subfamilies.
Run without optimization. All arithmetic here uses integers.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction
from copy import deepcopy
from itertools import permutations
from math import prod,gcd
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

def run(folder,review):
    n=0
    def put(tag,op,task):
        nonlocal n
        n+=1
        return proof(tag,op,task,folder,review)
    labs,records=split_labels()
    CC,aa=label_checks(records)
    for t in (0,4,23):
        cols=equations([r for r in records if t==0 or r[0]==t])
        for cut in (0,15):
            active=[{i:x for i,x in c.items() if i>=cut} for c in cols]
            assert set().union(*active)==set(range(cut,75))
            r,left=shrink(active)
            a=sorted(set().union(*left))
            s=put(f"all-{t}-{cut}","rank",dict(matrix=matrix(a,left)))["replay"]["rank"]
            print(t,cut,len(cols),r,s,r+s)
            assert r+s==(70 if cut==0 else 60)
    rs=put("four","rank",dict(matrix=matrix(sorted(set().union(*CC)),CC)))
    assert rs["replay"]["rank"]==34
    sa=put("labels","smith",dict(matrix=matrix(range(15),aa)))
    inv=sa["certificate"]["certificate"]["invariants"]
    print("unary Smith",inv)
    assert [s for s in inv if int(s)]==["1"]*9+["2"]
    ui=[{i:1} for i in ANCHORS]
    aug=put("anchored","smith",dict(matrix=matrix(range(15),aa+ui)))
    assert aug["certificate"]["certificate"]["invariants"]==["1"]*14+["2"]
    for i in range(15):
        job=dict(matrix=matrix(range(15),aa+[b for b in ui if i not in b]),rhs=[str(int(i==j)) for j in range(15)])
        r=put(f"x{i+1}","solve",job)
        assert r["replay"]["verdict"]==("inconsistent" if i in ANCHORS else "solution")
    raw=json.dumps(dict(labels=labs,records=records,edges=EE,matchings=P,core=CORE,triples=SAVED,
                        anchors=[i+1 for i in ANCHORS]),sort_keys=True,separators=(",",":")).encode()
    file=folder/"incidence.json"
    if review:assert file.read_bytes()==raw
    else:file.write_bytes(raw)
    print(n,"certificates, 25 configurations, 75 labels, 4 core configurations, 5 free coordinates")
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
