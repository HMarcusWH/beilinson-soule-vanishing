"""Exact word choices and projective gluing.
Run without optimization. All checks are exact.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations,product
from fractions import Fraction
from copy import deepcopy
from itertools import permutations
from math import prod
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




def rank(tag,rows,cols,expected,put):
    r=put(tag,"rank",dict(matrix=matrix(rows,cols)))["replay"]["rank"]
    assert r==expected,(tag,r,expected)
    return r
def solve(tag,rows,cols,target,exists,put):
    r=put(tag,"solve",dict(matrix=matrix(rows,cols),rhs=[str(target.get(u,0)) for u in rows]))
    assert r["replay"]["verdict"]==("solution" if exists else "inconsistent")

def combine(*terms):
    z=Counter()
    for c,u in terms:
        for i,k in u.items():z[i]+=c*k
    return {i:k for i,k in z.items() if k}


from fractions import Fraction as Q
from itertools import permutations,combinations,product
from collections import defaultdict,Counter,deque
from functools import cache
from pathlib import Path
import json
if not __debug__:raise SystemExit("Run without -O.")
X=(None,*map(Q,[0,1,17,59,137]))
def clean(z):return Counter({k:v for k,v in z.items() if v})
def omit(t,i):return t[:i]+t[i+1:]
def det(a,b):
    if a is None:return Q(1)
    if b is None:return Q(-1)
    return a-b
def normalize(p):
    a,b,c,*q=p
    return tuple(det(z,b)*det(c,a)/(det(z,a)*det(c,b)) for z in q)
@cache
def orbit(t):
    x=normalize(t)[0]
    return frozenset([x,1-x,1/x,1/(1-x),x/(x-1),1-1/x])
def good(t):
    return len(set(t))==len(t) and len({u for a in combinations(t,4) for u in orbit(a)})==6*len(list(combinations(t,4)))
@cache
def code(t):
    def score(i):return min(orbit(omit(t,i)))
    r=tuple(sorted(range(5),key=score))
    s=(-1)**sum(i>j for i,j in combinations(r,2))
    return s,normalize(tuple(t[i] for i in r))
def act(g,x):
    a,b,c,d=g
    y,z=(a,c) if x is None else (a*x+b,c*x+d)
    return Q(y,z) if z else None
def apply(g,t):return tuple(act(g,x) for x in t)
def inv(g):
    a,b,c,d=g
    return d,-b,-c,a
def move(t,w,G):
    for i in w:t=apply(G[i] if i>0 else inv(G[-i]),t)
    return t
def bd(z):
    w=Counter()
    for t,n in z.items():
        for i in range(len(t)):w[omit(t,i)]+=n*(-1)**i
    return clean(w)
def trans(g,z):return Counter({apply(g,t):n for t,n in z.items()})
def series(G,u,bridges=True):
    q,r=X[:5],X[:4]+X[-1:]
    g,h=G[1],G[2];l,m=apply(g,q),apply(h,r)
    sg=(u,X[0],X[1],X[4],l[2],l[3])
    sh=(u,m[0],X[1],X[2],X[5],m[3])
    cells=[(u,)+t for t in (l,m,q,r)]+([sg,sh] if bridges else [])
    V=[]
    for j in range(5):
        V.append(('A',(-1)**j,(u,)+omit(l,j)))
        V.append(('C',-(-1)**j,(u,)+omit(m,j)))
        if j<4:
            V.append(('B',-(-1)**j,(u,)+omit(q,j)))
            V.append(('B',(-1)**j,(u,)+omit(r,j)))
    if bridges:
        for i in range(6):
            V.append(('D',(-1)**i,omit(sg,i)))
            V.append(('E',(-1)**i,omit(sh,i)))
    return V,cells
def pairing(V,G):
    slots=defaultdict(list);edges=[]
    for i,(tag,n,P) in enumerate(V):
        for j in range(5):slots[omit(P,j)].append((i,j,n*(-1)**j,tag))
    remain={}
    for F,L in slots.items():
        if len(L)==1:
            remain[F]=L[0];continue
        assert len(L) in (2,4)
        p=[x for x in L if x[2]>0];n=[x for x in L if x[2]<0]
        if len(p)==2 and p[0][3]==n[0][3]:n.reverse()
        if len(p)==2:assert all(s[3]!=t[3] for s,t in zip(p,n))
        assert len(n)==len(p)
        edges.extend((x[:2],y[:2],()) for x,y in zip(p,n))
    for F,v in remain.items():
        if v[2]<0:continue
        match=[]
        for w in [(1,),(-1,),(2,),(-2,),(-1,2),(-2,1)]:
            if (D:=move(F,w,G)) in remain and remain[D][2]<0:match.append((D,w))
        assert len(match)==1,(F,match)
        D,w=match[0]
        edges.append((v[:2],remain[D][:2],w))
    assert {e for s,t,w in edges for e in [s,t]}==set(product(range(len(V)),range(5)))
    assert len(edges)*2==5*len(V)
    return edges
def evaluate(V,E,G):
    raw=Counter();proj=Counter();adj=defaultdict(set)
    for tag,n,P in V:
        assert good(P)
        raw[P]+=n
        s,q=code(P)
        proj[q]+=s*n
    drift={t:Counter() for t in G}
    for (i,j),(k,l),w in E:
        P,Q0=V[i],V[k]
        assert P[1]*(-1)**j==1 and Q0[1]*(-1)**l==-1
        F=omit(P[2],j)
        for t in w:
            new=move(F,[t],G)
            if t>0:drift[t][F]-=1
            else:drift[-t][new]+=1
            F=new
        assert F==omit(Q0[2],l)
        if not w:
            adj[i].add(k);adj[k].add(i)
    reached={0}
    while True:
        old=len(reached)
        reached|={j for i in reached for j in adj[i]}
        if old==len(reached):break
    assert len(reached)==len(V)
    assert {1,2}<={abs(w[0]) for a,b,w in E if len(w)==1}
    rb=bd(raw);out=Counter()
    for t,R in drift.items():
        assert not bd(R)
        out.update(trans(G[t],R));out.subtract(R)
    assert clean(out)==rb
    return clean(raw),clean(proj),{k:clean(y) for k,y in drift.items()}

def cone(x,C):
    assert all(x not in t for t in C)
    return Counter({(x,)+t:k for t,k in C.items()})
def at_proj5(C):
    z=Counter()
    for t,k in C.items():
        s,r=code(t)
        z[r]+=k*s
    return clean(z)
def from_words(C,R,G,b=Q(10007),c=Q(30011)):
    z=C.copy()
    for i,r in R.items():
        u=cone(b,r);assert bd(u)==r
        z.subtract(trans(G[i],u))
        z.update(u)
    z=clean(z)
    assert not bd(z)
    y=cone(c,z)
    assert bd(y)==z and at_proj5(bd(y))==at_proj5(C)
    return y
def vec(F,w,G):
    z=Counter()
    for i in w:
        t=move(F,[i],G)
        for q,a in bd({(F if i>0 else t):(-1 if i>0 else 1)}).items():z[abs(i),q]+=a
        F=t
    return clean(z)
def words(V,E,G):
    traces=Counter()
    for (i,j),(k,l),w in E:
        a=omit(V[i][2],j)
        assert move(a,w,G)==omit(V[k][2],l)
        traces.update(vec(a,w,G))
    return clean(traces)
def verify_case(G):
    V,S=series(G,Q(401))
    assert all(map(good,S))
    E=pairing(V,G)
    C,D,R=evaluate(V,E,G)
    assert not words(V,E,G)
    assert len(D)==len(C)==30 and len(bd(C))==18
    small=Counter(dict(zip(S,[-1,1,1,-1,1,1])))
    assert at_proj5(bd(small))==D
    y=from_words(C,R,G)
    print("automatic support",len(y),sum(not good(t) for t in y),len(D))
    return V,E,R,y,small

def tagq(t):return [None if x is None else str(x) for x in t]
def rows(z):return [[str(m),tagq(t)] for t,m in z.items()]
def face_ranks(tag,C,Y,put):
    raw=list(C);map1={code(t)[1] for t in raw}
    assert len(raw)==len(map1)==30
    def column(t):
        return {r:m for r,m in at_proj5(bd({t:1})).items()}
    targets=[column(t) for t in Y]
    rhs=at_proj5(C)
    basis=sorted(set(rhs).union(*(set(d) for d in targets)))
    solve(tag,basis,targets,rhs,True,put)
    for t,col in zip(Y,targets):
        if any(all(not d.get(r,0) for d in targets if d is not col) and rhs.get(r,0) for r in col):
            solve(tag+'-drop',basis,[d for d in targets if d is not col],rhs,False,put)
            break
    return (len(basis),len(Y))
def flows(V,E,G,tag,put,rels=None,success=True):
    rows=[];cols=[];edge=0
    for (i,j),(k,l),w in E:
        if not w:continue
        edge+=1
        face=omit(V[i][2],j)
        for word in (rels if w==(-1,2) and rels else [w]):
            assert move(face,word,G)==omit(V[k][2],l)
            z=vec(face,word,G);z[edge]=1
            cols.append(z)
    rows=sorted(set().union(*(set(z) for z in cols)),key=str)
    assert edge==9
    target={a:1 for a in range(1,edge+1)}
    solve(tag,rows,cols,target,success,put)
    r=rank(tag,rows,cols,len(cols),put)
    return (len(rows),r)
def cases(put):
    out=[]
    for name,b in [('free',Q(1013)),('relation',Q(1,1009))]:
        G={1:(1,1009,0,1),2:(1,0,b,1)}
        V,E,R,y,small=verify_case(G)
        C=Counter({t:n for _,n,t in V})
        assert all(map(good,y))
        r=flows(V,E,G,name+'-words',put)
        r0=face_ranks(name+'-cone',C,y,put)
        r1=face_ranks(name+'-small',C,small,put)
        assert len(y)==48 and len(small)==6
        print(name,len(V),len(E),"words",r,"direct",r0,"short",r1)
        out.append(dict(kind=name,g=[tagq(g) for g in G.values()],pentads=[[p,n,tagq(t)] for p,n,t in V],
                        edges=E,drift=[rows(R[i]) for i in [1,2]],cone=rows(y),short=rows(small)))
        if b<1:
            w0=(-1,2);wa=(-2,1,-2,1);wb=w0*4;wc=w0*7
            def change(v):return [(x,y,v if w==w0 else w) for x,y,w in E]
            X1,X2,X3=(words(V,change(w),G) for w in [wa,wb,wc])
            assert len(X1)==24 and set(X1.values())=={-1,1}
            assert not combine((1,X1),(1,X2))
            assert not combine((2,X2),(-1,X3))
            tests=[]
            for tag,wl,ok in [('left',[wa],False),('right',[wb],False),('far',[wc],False),
                              ('halves',[wa,wb],True),('signed',[wb,wc],True)]:
                tests.append((tag,flows(V,E,G,tag,put,wl,ok)))
            print("rewritten edge",tests)
            out[-1]['rewrites']=[wa,wb,wc]
    return out

def beta_check(put):
    W=tuple(range(5));P=list(permutations(W))
    V4=[(0,1,2,3),(1,0,3,2),(2,3,0,1),(3,2,1,0)]
    def parity(p):return (-1)**sum(a>b for a,b in combinations(p,2))
    def key4(p,i):
        t=omit(p,i)
        return min(tuple(t[j] for j in v) for v in V4)
    def fix(p):return sum(i==j for i,j in enumerate(p))
    def beta(p):return 4*fix(p)-3
    def ctype(p):
        seen=set();c=[]
        for i in W:
            n=0
            while i not in seen:
                seen.add(i);n+=1;i=p[i]
            if n:c.append(n)
        return tuple(sorted(c,reverse=True))
    def col(p):
        c={(0,I,tuple(p[i] for i in I)):parity(p) for k in range(3) for I in combinations(W,k)}
        for i in W:c[1+int(i==p[i]),i,key4(p,i)]=1
        return c
    cols=list(map(col,P))
    basis=sorted(set().union(*cols))
    ctx=sorted({ctype(p) for p in P})
    classes=[]
    for Q0 in ctx:
        group=Counter()
        for p,c in zip(P,cols):
            if ctype(p)==Q0:group.update(c)
        classes.append(clean(group))
    vs=combine(*[(beta(p),c) for p,c in zip(P,cols)])
    assert vs=={k:20 for k in basis if k[0]==2}
    for i,(size,r) in enumerate([(226,78),(346,119),(376,120)]):
        b=basis[:size]
        assert b==[r for r in basis if r[0]<=i]
        def cut(data):return [{k:v for k,v in c.items() if k[0]<=i} for c in data]
        rank('permutations-'+str(size),b,cut(cols),r,put)
        if i==1:rank('conjugacy',b,cut(classes),6,put)
        print("all permutations",size,len(P),"rank",r)
    assert all((1-parity(p))*(15-5*fix(p))==20*int(ctype(p)==(4,1))+30*int(ctype(p)==(3,2)) for p in P)
    return [beta(p) for p in P]

def run(folder,review):
    n=0
    def put(tag,op,task):
        nonlocal n
        n+=1
        return proof(tag,op,task,folder,review)
    H=cases(put)
    beta=beta_check(put)
    raw=json.dumps(dict(gluing=H,beta=beta),sort_keys=True,indent=1).encode()
    file=folder/"ordered.json"
    if review:assert file.read_bytes()==raw
    else:file.write_bytes(raw)
    print(n,"certificates, each including a negative control")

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
