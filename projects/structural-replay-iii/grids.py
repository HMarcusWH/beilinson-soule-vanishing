"""Signed lifts, cut identities and mixed matching assignments.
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

L0,out=split_labels()
fours=out[:15];mixs=out[15:]
occ=defaultdict(list)
N=Counter()
for i,(_,_,g,row) in enumerate(fours):
    for j,(k,e,s) in enumerate(row):
        if k>=15:
            occ[k].append((i,j,e))
def edge(j):
 g=mixs[j][2];return tuple(sorted([g[2],g[4]]))
def matching_cut(A,B):
 assert set(A).isdisjoint(B) and A in P and B in P
 K=[q for q in combinations(range(6),3) if q[0]==0 and all(sum(k in q for k in EE[j])==1 for j in A+B)]
 assert len(K)==1
 c=K[0]
 C=[i for i,(a,b) in enumerate(EE) if (a in c)!=(b in c) and i not in A+B]
 assert tuple(C) in P
 return c,tuple(C)
def mixed_matches(row):return tuple(p for p in P if all(row[j][0]>=15 for j in p))

def reorder():
    maps=[]
    for t in (4,23):
        reps=[(i,r) for i,(tt,h,g,z) in enumerate(out) if tt==t for r in [column(g,tt)]]
        for h in permutations(range(5)):
            S=column(h,t)
            i,R=next((i,R) for i,R in reps if Counter(R)==Counter(S) or
                     Counter(R)==Counter(x.inv() for x in S))
            inv=Counter(R)!=Counter(S)
            if inv:S=tuple(x.inv() for x in S)
            assert sign(h)*(-1 if inv else 1)==sign(out[i][2])
            def stars(T):return [tuple(sorted(x for ij,x in zip(EE,T) if l in ij)) for l in range(6)]
            a,b=stars(R),stars(S)
            assert set(a)==set(b) and len(set(a))==6
            f=[a.index(u) for u in b]
            assert all(S[k]==R[EE.index(tuple(sorted((f[r],f[s]))))] for k,(r,s) in enumerate(EE))
            maps.append([t,h,i,inv,f])
    return maps

def assignment():
    for _,h,g,row in fours:
        q=tuple(k for k,(i,e,s) in enumerate(row) if i<15)
        assert q in P
        assert len({row[k][0] for k in q})==1 and row[q[0]][0]//3==g[2]
        r=next(e for k,(i,e,s) in enumerate(row) if k in q and s==-1)
        assert sorted((row[k][1],row[k][2]) for k in q)==sorted([(r,-1),(r,-1),(-2*r,1)])
    aggregate=[Counter() for _ in range(5)]
    direct,bridge,within=Counter(),Counter(),Counter()
    for _,h,g,row in fours:
        for i,k,s in row:
            if i>=15:continue
            val=h//8*(1 if k>0 else -1)
            direct[i,abs(k),s]+=val
            aggregate[g[2]][i,abs(k),s]+=val
    assignments={}
    used=[]
    for j,(_,h,g,row) in enumerate(mixs):
        A,B=mixed_matches(row)
        part,C=matching_cut(A,B)
        assert all(abs(n)==s==1 for i,n,s in row)
        for fixed in sorted(set(range(5))-set(edge(j))):
            refs=[]
            for Q in (A,B):
                pack=[]
                for l in Q:
                    i,e,s=row[l]
                    assert sorted(fours[r][2][2] for r,k,s in occ[i])==sorted(set(range(5))-set(edge(j)))
                    r,k,f=next(t for t in occ[i] if fours[t[0]][2][2]==fixed)
                    assert e*h//24+f*fours[r][1]//8==0
                    pack.append([l,r,k,e*f])
                    used.append((r,k))
                assert len({p[1] for p in pack})==1 and len({p[3] for p in pack})==1
                assert tuple(sorted(p[2] for p in pack)) in P
                refs.append(pack)
            for k,(i,n,s) in enumerate(row):
                if i>=15:continue
                qty=n*(h//24)
                (bridge if k in C else within)[i,1,1]+=qty
                aggregate[fixed][i,1,1]+=qty
            assignments[f"{j}.{fixed}"]=dict(g=g,Q=[A,B],cut=part,third=C,refs=refs)
    assert sorted(used)==sorted((r,k) for r,(_,_,g,row) in enumerate(fours)
                        for k,(i,n,s) in enumerate(row) if i>=15)
    assert len(used)==len(set(used))==180
    assert len(assignments)==30
    assert len(direct)==30 and len(bridge)==len(within)==15
    for i in range(15):
        s=(-1)**(i//3)
        assert direct[i,1,-1]==-2*s and direct[i,2,1]==s
        assert bridge[i,1,1]==6*s and within[i,1,1]==12*s
        for fixed in range(5):
            H=aggregate[fixed]
            a=int(i//3==fixed)
            assert H[i,1,1]==(4-2*a)*s and H[i,1,-1]==-2*a*s and H[i,2,1]==a*s
    return assignments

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

def cuts(put):
    sets=[{0,*p} for p in combinations(range(1,6),2)]
    def cut(t):return {j:1 for j,(a,b) in enumerate(EE) if (a in t)!=(b in t)}
    cols=[cut(t) for t in sets]
    assert all(len(u)==9 for u in cols)
    assert sum(map(Counter,cols),Counter())==Counter({i:6 for i in range(15)})
    r=range(15)
    changes=[combine((1,u),(-1,cols[0])) for u in cols[1:]]
    rank("all-cuts",r,cols,10,put)
    rank("cut-changes",r,changes,9,put)
    rank("vertices",r,[{k:1 for k,e in enumerate(EE) if i in e} for i in range(6)],6,put)
    for i,j,k,l,a,b in permutations(range(6)):
        v=combine((1,cut({a,i,l})),(1,cut({a,j,k})),(-1,cut({a,i,k})),(-1,cut({a,j,l})))
        assert v=={EE.index(tuple(sorted(p))):m for p,m in
                  [((i,k),2),((j,l),2),((i,l),-2),((j,k),-2)]}
    solve("rectangle",r,changes,{1:1,6:1,2:-1,5:-1},True,put)
    solve("single-edge",r,changes,{1:1},False,put)
    seq=[]
    for A,B in combinations(P,2):
        if set(A).intersection(B):continue
        s,C=matching_cut(A,B)
        seq.append([A,B,s,C])
    assert len(seq)==60 and len({s for _,_,s,_ in seq})==10
    for i,(t,col) in enumerate(zip(sets,cols)):
        fam=[p for p in P if set(p)<=set(col)]
        assert len(fam)==6
        left=next(f for f in combinations(fam,3) if len(set().union(*f))==9)
        right=[p for p in fam if p not in left]
        assert len(set().union(*right))==9
        assert all(len(set(a)&set(b))==1 for a in left for b in right)
        rank("line-products-"+str(i),sorted(col),[{j:1 for j in p} for p in fam],5,put)
    return seq

def grid_checks(put):
    # A finite interval of the additive infinite cyclic group, with no wraparound.
    def box(i,j,k,l,g):return {3*i+j:g,3*i+l:-g,3*k+j:-g,3*k+l:g}
    def delta(s):
        for j in range(3):
            assert not sum(v for a,v in s.items() if a//3==j)
            assert not sum(v for a,v in s.items() if a%3==j)
        return {(j,t):1 for j,t in s.items() if t}
    dims=[]
    for K in (1,2,3,5,8,13):
        rows=[(i,r) for i in range(9) for r in range(-K,K+1) if r]
        base=[delta(box(i,j,2,2,1)) for i,j in product(range(2),repeat=2)]
        repairs=[]
        for i,j in product(range(3),repeat=2):
            for x,y in [(1,-1)]+[(s,s*g) for s in (-1,1) for g in range(1,K)]:
                u,v=box(i,j,(i+1)%3,(j+1)%3,x),box(i,j,(i+2)%3,(j+2)%3,y)
                w=combine((1,delta(combine((1,u),(1,v)))),(-1,delta(u)),(-1,delta(v)))
                assert {k for k,r in w}=={3*i+j}
                assert sum(r*n for (k,r),n in w.items())==0
                repairs.append(w)
        d=rank("box-"+str(K),rows,base+repairs,18*K-5,put)
        solve("invalid-moment-"+str(K),rows,base+repairs,{(0,1):1},False,put)
        # One nontrivial target with the same four anchor moments as a rectangle.
        target={(0,-K):-1,(2,K):-1,(6,K):-1,(8,-K):-1}
        solve("valid-moment-"+str(K),rows,base+repairs,target,True,put)
        dims.append([K,len(rows),d])
    return dims

def incidence(put,assigned):
    # The 180 distinguishable occurrences, indexed in the order of the four-type inputs.
    rows=[(r,k) for r,(_,_,_,row) in enumerate(fours) for k,(i,n,s) in enumerate(row) if i>=15]
    cols=[{(r,k):sign for trip in rec["refs"] for l,r,k,sign in trip} for rec in assigned.values()]
    rhs={(r,k):-fours[r][1]//8 for r,k in rows}
    rank("distinct-slots",rows,cols,30,put)
    solve("triple-allocation",rows,cols,rhs,True,put)
    solve("leave-one-out",rows,cols[:-1],rhs,False,put)
    # A coarser incidence matrix after the three lifts per edge are identified.
    compressed=[combine(*((1,cols[3*i+q]) for q in range(3))) for i in range(10)]
    rank("coarse-slots",rows,compressed,10,put)
    solve("coarse-with-signs",rows,compressed,rhs,True,put)
    for j in range(5):
        used=[c for key,c in zip(assigned,cols) if key.endswith("."+str(j))]
        keys=[(r,k) for r,k in rows if fours[r][2][2]==j]
        assert len(keys)==36 and len(used)==6
        solve("fixed-"+str(j),keys,used,rhs,True,put)

def field_check(size):
    # Test the correction at pairs of conjugate values over a split algebra.
    # size=16 uses F_2[w]/(w^4+w+1).
    def add(a,b):return a^b if size==16 else (a+b)%size
    def neg(a):return a if size==16 else (-a)%size
    def mul(a,b):
        if size!=16:return a*b%size
        c=0
        while b:
            if b&1:c^=a
            a<<=1
            if a&16:a^=19
            b>>=1
        return c
    inv={a:next(b for b in range(1,size) if mul(a,b)==1) for a in range(1,size)}
    class S(tuple):
        def __add__(x,y):return S(add(a,b) for a,b in zip(x,y))
        def __sub__(x,y):return S(add(a,neg(b)) for a,b in zip(x,y))
        def __mul__(x,y):return S(mul(a,b) for a,b in zip(x,y))
        def __truediv__(x,y):return S(mul(a,inv[b]) for a,b in zip(x,y))
        def bar(x):return S(reversed(x))
        def unit(x):return 0 not in x
        def eps(x):return x/x.bar()
    one=S((1,1))
    L=[S((x,inv[x])) for x in range(1,size)]
    def config(A,B,U,V,t):
        R,Z=(t,A*U,B*U*V),(t*U*V,A,B*U)
        assert prod(R,start=one)==prod(Z,start=one)
        d=R[0]+R[1]+R[2]-Z[0]-Z[1]-Z[2]
        M=[z/r for r in R for z in Z]
        if one in M or not d.unit():raise ValueError()
        q=d.eps()/prod(R,start=one)
        r,z=[q*x for x in R],[q*x for x in Z]
        assert all(w in L and w!=one for w in r+z)
        assert prod((one-w for w in r),start=one)==prod((one-w for w in z),start=one)
        return M,r+z,(one-U*V)/d
    def alter(A,B,C):
        k=(one-B-one/C)/(A-B)
        U=(one-k)/(one-k.bar())
        V=k.bar()/k
        assert U in L and V in L
        assert (U-one)/(U*V-one)==k
        return U,V
    count,nontrivial,tried=0,0,set()
    for A,B,U,V in product(L[1:],repeat=4):
        if (A,B) in tried:continue
        try:m,x,c=config(A,B,U,V,one)
        except ValueError:continue
        assert alter(A,B,c)==(U,V)
        for t in L[1:]:
            try:n,y,_=config(A,B,U,V,t)
            except ValueError:continue
            for w in L[1:]:
                cp=c+w*(one+c*(t-one))
                try:
                    up,vp=alter(A,B,cp)
                    mp,xp,c1=config(A,B,up,vp,one)
                    np,yp,_=config(A,B,up,vp,t)
                except (ValueError,KeyError):continue
                assert cp==c1
                goal=(one+w*(t-one)).eps()
                for j in range(9):
                    assert np[j]*m[j]==mp[j]*n[j]
                    if j not in (2,3):assert Counter([np[j],m[j]])==Counter([mp[j],n[j]])
                assert all(yp[j]*x[j]/(xp[j]*y[j])==goal for j in range(6))
                count+=1
                nontrivial+=int(goal!=one)
        tried.add((A,B))
        if count>=350:break
    assert nontrivial>30
    print("Split-algebra check",size,count,nontrivial)
    return [size,count,nontrivial]

def symmetry(words,put):
    # Canonical representative in type (2,3). Detect which edges can be averaged.
    H=[(h,i,inv,f) for t,h,i,inv,f in words if i==15]
    assert len(H)==12 and all(bool(inv)==(sign(h)==-1) for h,i,inv,f in H)
    A,B=mixed_matches(mixs[0][-1])
    part,C=matching_cut(A,B)
    D=sorted(set(range(15))-set(A+B+C))
    assert part==(0,4,5) and D==[3,4,5,6,9,14]
    def move(j,f):return EE.index(tuple(sorted(f[i] for i in EE[j])))
    classes=[D,sorted(A+B),sorted(C)]
    assert {tuple(sorted(move(j,f) for j in D)) for _,_,_,f in H}=={tuple(D)}
    orbits=[]
    for group in classes:
        cols=[]
        for j in group:
            C0=Counter(move(j,f) for _,_,_,f in H)
            assert C0==Counter({i:12//len(group) for i in group})
            cols.append(C0)
            orbits.append([j,sorted(C0.items())])
        rank("orbit-"+str(group[0]),group,cols,1,put)
    for t,h,i,inv,f in words:
        if i<15:continue
        L=column(h,t)
        ref=column(out[i][2],t)
        assert all((L[j].inv() if inv else L[j])==ref[move(j,f)] for j in D)
    return orbits
def run(folder,review):
    n=0
    def put(tag,op,task):
        nonlocal n
        n+=1
        return proof(tag,op,task,folder,review)
    words=reorder()
    orbits=symmetry(words,put)
    covers=assignment()
    print(len(words),"reorderings",len(covers),"matched pairs of triples",6*len(covers),"distinct slots")
    cc=cuts(put)
    dims=grid_checks(put)
    print("disjoint pairs of matchings",len(cc),"marginal ranks",dims)
    incidence(put,covers)
    cases=[field_check(k) for k in (13,16,19,23)]
    raw=json.dumps(dict(orbits=orbits,reorderings=words,blocks=out,labels=L0,assignments=covers,disjoint=cc,
                        dimensions=dims,arithmetic=cases),sort_keys=True,separators=(",",":")).encode()
    file=folder/"incidence.json"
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
