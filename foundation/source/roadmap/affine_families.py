"""Exact affine and inversion simultaneous fillings over independent parameters."""
from argparse import ArgumentParser
from collections import defaultdict
from unittest.mock import patch
from copy import deepcopy
from functools import lru_cache, reduce
from itertools import combinations
from math import gcd
from fractions import Fraction
import json
from pathlib import Path
import sys,os

if not __debug__:
    raise RuntimeError("Enable assertions")


def addto(a,b,k=1):
    for i,x in b.items():
        v=a.get(i,0)+k*x
        if v:
            a[i]=v
        else:
            a.pop(i,None)
    return a


def combine(C,u):
    z={}
    for i,x in u.items():
        addto(z,C[i],x)
    return z


def scale(v,a):
    return {i:a*x for i,x in v.items() if a*x}


def norm(v):
    g=reduce(gcd,v.values(),0)
    return {i:a//g for i,a in v.items()} if g>1 else v


def reduce_columns(cols):
    # Columns are integral. Pivots certify the rank from below. Each
    # relation has its own new final coordinate and is checked below.
    piv={}
    ker=[]
    for j,c in enumerate(cols):
        x=c.copy()
        y={j:1}
        while x:
            k=min(x)
            if k not in piv:
                piv[k]=(x,y)
                break
            u,v=piv[k]
            g=gcd(x[k],u[k])
            a,b=u[k]//g,-x[k]//g
            x=addto(scale(x,a),u,b)
            y=addto(scale(y,a),v,b)
        else:
            y=norm(y)
            assert max(y)==j and not combine(cols,y)
            ker.append(y)
    assert len(ker)+len(piv)==len(cols)
    return len(piv),ker


def rank(cols):
    return reduce_columns(cols)[0]


def sign(t):
    return 1-2*(sum(i>j for i,j in combinations(t,2))%2)


def bd(v):
    result={}
    for t,b in v.items():
        for j in range(len(t)):
            addto(result,{t[:j]+t[j+1:]:b},(-1)**j)
    return result


# Polynomials in a_i. Exponent vectors encoded in base 9.
# The inputs are ratios of linear polynomials. No product tested
# for equality below has degree more than six in any variable.
def mul(p,q):
    acc={}
    for i,x in p.items():
        for j,y in q.items():
            addto(acc,{i+j:x*y})
    return acc


def lin(i,m,b):
    return {e:c for e,c in [(9**i,m),(0,b)] if c}


def cn(c):
    return {0:c} if c else {}


def at(p):
    # One regular ordered specialization, only used for sorting
    # and ruling out candidate affine equalities.
    def power(e):
        v=1
        i=0
        while e:
            v*=[137,1009,5347,9283,29789,53101][i]**(e%9)
            e//=9
            i+=1
        return v
    return sum(c*power(e) for e,c in p.items())


def menu(data,free=()):
    # Fixed order followed by reciprocal pairs. First point = infinity.
    seeds=[cn(2)]
    for i,typ in enumerate(data):
        seeds.extend(lin(i,m,b) for m,b in [(-1,0),(1,1),(2,1)][:min(typ,3)])
    seeds.extend(lin(i,m,b) for i,m,b in free)
    P=[(cn(1),cn(0)),(cn(0),cn(1)),(cn(1),cn(1)),(cn(-1),cn(1))]
    for f in seeds:
        P.extend([(f,cn(1)),(cn(1),f)])
    return P


def invert(t):
    return tuple(i if i in (2,3) else i^1 for i in t)


def anti(t):
    u=invert(t)
    return norm(addto({t:1},{tuple(sorted(u)):-sign(u)}))


def affine(P):
    value=[None]+[Fraction(at(p),at(q)) for p,q in P[1:]]
    assert len(set(value))==len(P)
    @lru_cache(None)
    def det(i,j):
        a,b=P[i]
        c,d=P[j]
        return addto(mul(a,d),mul(c,b),-1)
    @lru_cache(None)
    def ratio(i,j,k):
        return (mul(det(k,i),P[j][1]),mul(det(j,i),P[k][1]))
    def exact(x,y):
        for u,v in zip(x[2:],y[2:],strict=True):
            a,b=ratio(x[0],x[1],u)
            c,d=ratio(y[0],y[1],v)
            if mul(a,d)!=mul(b,c):
                return False
        return True
    pool=defaultdict(list)
    def id_of(t):
        has=t[0]==0
        order=tuple(sorted(t[int(has):],key=value.__getitem__))
        # Every affine identification specializes to a monotone map.
        def code(x):
            u,v=map(value.__getitem__,x[:2])
            return tuple((value[j]-u)/(v-u) for j in x[2:])
        pos,neg=code(order),code(order[::-1])
        choices=([order] if pos<=neg else [])+([order[::-1]] if neg<=pos else [])
        key=has,min(pos,neg)
        for k,r in pool[key]:
            for x in choices:
                if exact(r,x):
                    return {} if k<0 else {k:sign(x)}
        # A reversal gives the only possible odd automorphism.
        dead=pos==neg and sign(order)!=sign(order[::-1]) and exact(order,order[::-1])
        k=-1 if dead else id_of.size
        id_of.size+=1
        pool[key].append((k,choices[0]))
        return {} if dead else {k:sign(choices[0])}
    id_of.size=0
    return id_of


def diagram(P,keep=lambda t:True):
    orbit=affine(P)
    def cut(j):
        A={t:orbit(t) for t in combinations(range(len(P)),j) if keep(t)}
        N=[u for t in A if (u:=anti(t)) and min(u)==t]
        cols=[combine(A,z) for z in N]
        assert all(len(v)<=2 for v in cols)
        r,k=reduce_columns(cols)
        both=[combine(N,w) for w in k]
        assert all(not combine(A,z) for z in both)
        return A,N,cols,both
    A,N,J,U=cut(3)
    B,M,K,V=cut(4)
    if not U:
        assert not V
    dU=[bd(u) for u in U]
    _,K3=reduce_columns(dU)
    Z=[combine(U,k) for k in K3]
    S=[bd(v) for v in V]
    for v in Z+S:
        assert not bd(v) and not combine(A,v)
    assert rank(Z)==len(Z)==rank(Z+S)
    return dict(A=A,N=N,J=J,U=U,B=B,M=M,K=K,V=V,Z=Z,S=S,dU=dU)


def mat(R,C):
    index={x:i for i,x in enumerate(R)}
    return dict(rows=len(R),columns=len(C),entries=sorted(
        [[index[x],j,v] for j,y in enumerate(C) for x,v in y.items() if v]))
def task(A,B):
    rows=sorted({x for c in A+B for x in c})
    return dict(S=mat(rows,A),T=mat(rows,B))

def rank_input(cols):
    return dict(matrix=mat(sorted({i for c in cols for i in c}),cols))


def chunks(C,budget=960):
    # Row-disjoint chunks by connected components of the incidence graph.
    inv=defaultdict(list)
    for i,c in enumerate(C):
        for k in c:
            inv[k].append(i)
    seen=set()
    used=set()
    piece=[]
    for i,col in enumerate(C):
        if not col or i in seen:
            continue
        take=[i]
        seen.add(i)
        for j in take:
            for k in C[j]:
                if k not in used:
                    used.add(k)
                    for h in inv[k]:
                        if h not in seen:
                            seen.add(h)
                            take.append(h)
        if piece and len(piece)+len(take)>budget:
            yield piece
            piece=[]
        piece.extend(C[j] for j in take)
    if piece:
        yield piece
    assert used==set(inv)
    assert len(seen)==sum(map(bool,C))


def check(name,op,request):
    path=folder/(name+".json")
    if replay:
        cert=json.loads(path.read_bytes())["certificate"]
    else:
        ans=getattr(L,"linear_"+op)(**request,detail=True)
        assert ans["verified"] and ans["checked"]
        cert=ans["certificate"]
    with patch.dict(os.environ,ENCABULATOR_NATIVE="",ENCABULATOR_LINEAR=""):
        checked=L.linear_check(**request,certificate=cert)
        assert checked["verified"] and checked["checker"]=="python"
        bad=deepcopy(request)
        key="T" if op=="reduce" else "matrix"
        bad[key]["entries"][0][-1]*=-1
        try:
            L.linear_check(**bad,certificate=cert)
        except ToolFailure as e:
            assert e.code==Code.REJECTED
        else:
            raise AssertionError("altered sign accepted")
    doc=dict(request=request,certificate=cert,replay=checked["replay"])
    blob=json.dumps(doc,sort_keys=True,separators=(",",":")).encode()
    if replay:
        assert path.read_bytes()==blob
    else:
        with path.open("xb") as f:
            f.write(blob)
    return doc


def cert_rank(name,cols):
    r=sum(check(name+"-"+str(i),"rank",rank_input(piece))["replay"]["rank"]
          for i,piece in enumerate(chunks(cols)))
    assert r==rank(cols)
    return r


def solve(name,D,Z,res):
    A=D["S"]
    doc=check(name,"reduce",task(A,Z))
    assert doc["replay"]["residual_dimension"]==res==rank(A+Z)-rank(A)
    if res==0:
        X=doc["certificate"]["certificate"]["X"]
        out=[{} for _ in Z]
        for i,j,c in X["entries"]:
            out[j][i]=Fraction(c)
        for j,x in enumerate(out):
            y=combine(D["V"],x)
            assert bd(y)==Z[j] and not combine(D["B"],y)
            inv={}
            for t,c in y.items():
                u=invert(t)
                addto(inv,{tuple(sorted(u)):sign(u)*c})
            assert addto(inv,y)=={}
        print(name,len(Z),"reconstructed",flush=True)
    else:
        print(name,len(Z),"remaining",res,flush=True)


def variant(n,big):
    if big:
        return menu([3]*n,[(i,m,b) for i in range(n) for m,b in [(1,2),(-1,1)]])
    return menu([3]*n)


def supp(t,n):
    return frozenset((i-6)//6 if i<6*(n+1) else (i-6*(n+1))//4 for i in t if i>=6)


def inspect(n,big):
    name=("large" if big else "small")+str(n)
    def top(t):
        return len(supp(t,n))==n
    def projected(C):
        return [{t:v for t,v in c.items() if top(t)} for c in C]
    D=diagram(variant(n,big),top if n>2 else (lambda t:True))
    for j,N,K,V in [(3,"N","J","U"),(4,"M","K","V")]:
        r=cert_rank(name+"-a"+str(j),D[K])
        assert r+len(D[V])==len(D[N])
    assert len(D["U"])-cert_rank(name+"-del",D["dU"])==len(D["Z"])
    assert cert_rank(name+"-z",D["Z"])==len(D["Z"])
    T,B=len(D["Z"]),cert_rank(name+"-b",D["S"])
    if n<=2:
        u,v,t,b=[cert_rank(name+"-pr"+k,projected(D[k])) for k in ["U","V","Z","S"]]
        expected=[(10,5,5,5),(106,72,79,69),(66,66,66,66)] if big else [
            (10,5,5,5),(38,26,27,25),(22,22,22,22)]
        assert (u,v,t,b)==expected[n]
        sums=tuple(sum(a*x for a,x in zip([1,n,n*(n-1)//2],col)) for col in zip(*expected))
        assert (len(D['U']),len(D['V']),T,B)==sums
        if n==2:
            assert u==v==b
    else:
        assert not D["U"] and not D["V"]
    print(name,len(D["J"]),len(D["K"]),len(D["U"]),len(D["V"]),T,B,flush=True)
    return D


# A second extension. The two pairs in the supplied extension have
# already been added. Each tuple below represents (ax+b)/(cx+d).
second=[(-1,-1,0,1),(1,0,0,1),(-2,1,0,1),(-1,0,1,-2),(-1,-3,1,1)]


def enlarge(indices):
    P=variant(1,True)
    for i in indices:
        a,b,c,d=second[i]
        p,q=lin(0,a,b),lin(0,c,d)
        P.extend([(p,q),(q,p)])
    return P


def next_stage():
    old=diagram(variant(1,True))['Z']
    gaps=[0,3,3,1,1,1]
    for i,g in enumerate(gaps):
        indices=[j for j in range(5) if j+1!=i]
        D=diagram(enlarge(indices))
        name="next"+str(i)
        solve(name,D,old,g)
        b=cert_rank(name+"-b",D["S"])
        for j,K,V in [(3,"J","U"),(4,"K","V")]:
            assert cert_rank(name+"-a"+str(j),D[K])==len(D[K])-len(D[V])
        assert len(D["U"])-cert_rank(name+"-del",D["dU"])==len(D["Z"])
        if not i:
            assert (len(D['Z']),b)==(313,307)
        print(name,len(D['Z']),b,g,flush=True)

def run():
    base=inspect(0,False)
    solve("base",base,base["Z"],0)
    for n in [1,2,3,4]:
        old=inspect(n,False)
        new=inspect(n,True)
        if n>2:
            continue
        solve(f"old{n}",old,old["Z"],2*n)
        solve(f"both{n}",new,old["Z"],0)
        if n==1:
            for i,f in enumerate([(0,1,2),(0,-1,1)]):
                mid=diagram(menu([3],[f]))
                assert (len(mid["Z"]),rank(mid["S"]))==[(54,48),(55,49)][i]
                solve(f"partial{i}",mid,old["Z"],1)
    next_stage()
    print("complete","review" if replay else "solve",len(list(folder.glob("*.json"))))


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
    replay,folder=args.replay,args.out
    if replay:
        os.environ.update(ENCABULATOR_LINEAR="",ENCABULATOR_NATIVE="")
    else:
        if args.native:
            os.environ["ENCABULATOR_NATIVE"]=str(args.native.resolve(strict=True))
        folder.mkdir()
    run()
