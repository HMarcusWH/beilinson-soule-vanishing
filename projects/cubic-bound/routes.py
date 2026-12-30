"""Two covers and six changes of frame in weight two.
Run without optimization. All arithmetic here uses integers.
"""
from argparse import ArgumentParser
from collections import deque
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



PATHS=[["ab4",[-1,0,0,-4],[-8,-1,6,2],"1203 1023 0213 1203 0123"],["ac4",[-1,0,0,2],[4,3,-2,2],"1023 0213 0321"],["bc4",[0,2,0,-1],[-5,-1,6,-2],"0321 0231 0123"],["ab23",[-1,-3,1,1],[8,-2,0,2],"1023 0321 0231"],["ac23",[-2,-6,-1,-1],[7,-1,1,-9],"1023 1203 0231 1023 0321 1302 0123"],["bc23",[2,2,-1,-1],[3,-1,3,1],"0123 0231 0321 0132 0312"]]
WEIGHTS=[[1,-2,0,-5,-5],[1,1,0,1,0],[-1,-1,-1,-4,-4],[-1,1,-2,-2],[1,2,0,2],[-2,-1,-4,-6]]
NAMES=["ab4","ac4","bc4","ab23","ac23","bc23"]

def frame(m,t):
    v=list(m);a,b,c,d=t
    v[a]=m[b]-m[a];v[d]=m[c]-m[d]
    return tuple(v)
perm=[(a,b,c,d) for a,b,c,d in permutations(range(4)) if a<d]
def key(m):return min(tuple(sorted(m)),tuple(sorted(-t for t in m)))
def short(m,eps,avoid=lambda m,path,t:False):
    queue=deque([(m,[])])
    seen={key(m)}
    while queue:
        v,path=queue.popleft()
        if sum(map(abs,v))==1 or eps==1 and key(v)==(-1,-1,0,0):return v,path
        for t in perm:
            if avoid(m,path,t):continue
            u=frame(v,t)
            if key(u) in seen:continue
            seen.add(key(u))
            queue.append((u,path+[t]))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))

def signs(a):
    x,y,c,d=a
    return ((y+c+d,y,0,x+y+c+d,x+y+d,d),(x+y+c+d,x+c+d,x+y+c,x,c,0))

def maps(v,t):
    a,b,c,d=t
    u=list(v)
    u[b]+=v[a];u[c]+=v[d];u[a]*=-1;u[d]*=-1
    return tuple(u)

def zeros():
    return [0]*5

def seed(i):
    # Sign bit and four or five exponents, padded by zero.
    if i<3:
        A=((0,0,4,0,0,0),(1,1,1,0,1,-1))
        B=((1,1,1,-1,0,1),(1,0,1,0,0,0))
        C=((0,0,1,1,1,0),(0,0,-2,0,0,0))
    else:
        A=((1,-3,5,0,0,0),(0,1,-1,0,0,0))
        B=((1,1,-1,-1,0,0),(0,-1,-1,1,0,0))
        C=((0,-1,-1,0,1,0),(1,1,5,0,-1,0))
    left,right=[(A,B),(A,C),(B,C)][i%3]
    return [*left,*[tuple(-x for x in r) for r in right]]

def latent(i):
    v=WEIGHTS[i]
    a,b=v[:2]
    if i<3:
        assert a*b and a+min(3*b,0)!=0
        z=a+min(3*b,0)
        assert v[2:]==[min(a,0),z,min(z,0)]
    else:
        assert a and 2*a!=6*b
        assert v[2:]==[min(2*a,0),min(2*a,6*b)]
    return [0]+v+[0]*(5-len(v))

def relation(i,seed,m):
    r=[dot(q,m) for q in zip(*seed)]
    return all(x==0 for x in r[1:]) and r[0]%2==int(i>=4)

def unique(v):
    assert v.count(min(v))==1
    return v.index(min(v))+1

def sparse(cols):
    return matrix(range(len(cols[0])),[{j:x for j,x in enumerate(v) if x} for v in cols])

def eye(n):
    return [tuple(int(i==j) for j in range(n)) for i in range(n)]

def expand(w,charge):
    p=list(range(4));ops=[]
    def place(t):
        for i,k in enumerate(t):
            j=p.index(k)
            while j>i:
                ops.append("stu"[j-1])
                p[j],p[j-1]=p[j-1],p[j]
                j-=1
    for t in w:
        place(t)
        ops.append("f")
    place(sorted(p,key=lambda j:-charge[j]))
    return "".join(ops)

def crossing(i,put):
    name,m,wt,path=PATHS[i]
    m,wt=tuple(m),tuple(wt)
    word=[tuple(map(int,t)) for t in path.split()]
    assert all(t in perm for t in word)
    assert name==NAMES[i]
    A=seed(i)
    assert wt==tuple(dot(row,latent(i)) for row in A)
    assert relation(i,A,m) and sum(m)%3!=0 and gcd(*m)==1
    # The search identifies a tuple with its negative and its permutations.
    # It stops at a unit or at a cancelling pair for a positive product.
    sign=(-1)**int(i>=4)
    assert len(short(m,sign)[1])==len(word)
    x=list(zip(*A))
    basis=eye(4)
    places=[]
    for j,t in enumerate(word):
        d,n=signs([wt[q] for q in t])
        places.append([unique(d),unique(n)])
        a=frame(m,t)
        wt2=maps(wt,t)
        assert dot(m,wt)==dot(a,wt2)
        x=[maps(v,t) for v in x]
        basis=[maps(v,t) for v in basis]
        m,wt=a,wt2
        assert relation(i,list(zip(*x)),m)
    assert sorted(m)==([0,0,1,1] if i<4 else [0,0,0,1])
    ops=expand(word,m)
    lean=Path(__file__).parent/"lean/Research/CubicPaths.lean"
    if not lean.exists():lean=Path(__file__).parent/"project/Research/CubicPaths.lean"
    assert f"def {name} : List Op := [{','.join(ops)}]" in lean.read_text(encoding="utf-8")
    print(name,len(word),ops,"minima"," ".join(str(a)+str(b) for a,b in places))
    rep=put(name+"-map","smith",dict(matrix=sparse(basis)))
    assert rep["replay"]["rank"]==4
    # Independent inverse check over the integers.
    for e,v in zip(eye(4),basis):
        for t in word[::-1]:v=maps(v,t)
        assert e==v
    linear_chain(name,len(word),put)
    return places

def linear_chain(name,steps,put):
    # One row per symbol in the path. Each edge kills the sum of
    # its two neighbours. The final row is killed by degree drop.
    n=steps+1
    cols=[{i:1,i+1:1} for i in range(steps)]
    def test(active,t,ok):
        task=dict(matrix=matrix(range(n),active),rhs=["1"]+["0"]*steps)
        proofdata=put(name+t,"solve",task)
        assert proofdata["replay"]["verdict"]==("solution" if ok else "inconsistent")
    test(cols,"-without-last",False)
    test(cols+[{steps:1}],"-with-last",True)

def plus(f,g):
    h=f.copy()
    for i,c in g.items():
        h[i]=h.get(i,0)+c
        if not h[i]:del h[i]
    return h
def times(f,g):
    h={}
    for (i,j),a in f.items():
        for (k,l),b in g.items():
            t=i+k,j+l
            h[t]=h.get(t,0)+a*b
    return {t:v for t,v in h.items() if v}
ONE={(0,0):1}
class Frac:
    def __init__(self,a,b=ONE):
        if type(a)==int:a={(0,0):a} if a else {}
        self.a=a;self.b=b
        assert b
    def __mul__(self,y):
        if type(y)==int:y=Frac(y)
        return Frac(times(self.a,y.a),times(self.b,y.b))
    __rmul__=__mul__
    def __neg__(self):return self*(-1)
    def __add__(self,y):
        if type(y)==int:y=Frac(y)
        return Frac(plus(times(self.a,y.b),times(self.b,y.a)),times(self.b,y.b))
    __radd__=__add__
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return -self+y
    def __pow__(self,n):
        if n<0:return Frac(self.b,self.a)**(-n)
        r=Frac(1)
        for _ in range(n):r=r*self
        return r
    def __truediv__(self,y):return self*y**-1
    def __rtruediv__(self,y):return self**-1*y
    def __eq__(self,y):
        if type(y)==int:y=Frac(y)
        return times(self.a,y.b)==times(self.b,y.a)

def covers():
    s=Frac({(1,0):1}); t=Frac({(0,1):1})
    for j in range(2):
        if j==0:
            u=s; v=s*(1-t**3)
            U=(u-v)/(v*(u-1)); W=-1/(u-1)
            h=v*(s-1)*t
            row=[Frac(-1),s,t,s-1,v,v-1]
            pi=(1,3,2,4,0);base=(0,2,3,4,1)
        else:
            u=s**2;v=t**6
            U=-v/(u-v); W=v*(u-1)/(u-v)
            h=(u-v)/(s*t)
            row=[Frac(-1),s,t,u-1,u-v,Frac(1)]
            pi=(1,3,4,0,2);base=(1,2,0,4,3)
        assert any(all(pi[g[i]]==g[base[i]] for i in range(5)) for g in permutations(range(5)))
        # In both permutations the new point at infinity is old zero.
        b=u; c=1 if j==0 else v
        def renorm(x):
            if x is None:return c/(c-b)
            return c*(x-b)/(x*(c-b))
        pts=[None,Frac(0),Frac(1),u,v]
        assert renorm(pts[pi[3]])==U and renorm(pts[pi[4]])==W
        ac=(h*U/u,h*(1-W)/(1-v))
        bd=(h*(1-U)/(1-u),h*W/v)
        he=(h,h*(U-W)/(u-v))
        assert ac[0]*he[1]==bd[1]**2 if j==0 else he[1]*bd[0]*bd[1]*h==-ac[0]*ac[1]**3
        for l,(a,b) in enumerate([(ac,bd),(ac,he),(bd,he)]):
            i=j*3+l
            v=(*a,1/b[0],1/b[1])
            inputs=seed(i)
            for x,r in zip(v,inputs,strict=True):
                value=prod(y**n for y,n in zip(row,r,strict=True))
                assert x==value
            assert prod(x**n for x,n in zip(v,PATHS[i][1],strict=True))==(-1)**int(i>=4)
    print("both covers checked over Z, including signs and both permutations")

def run(folder,review):
    n=0
    def put(tag,op,task):
        nonlocal n
        n+=1
        return proof(tag,op,task,folder,review)
    covers()
    steps=[crossing(i,put) for i in range(6)]
    assert sum(map(len,steps))==26
    log=json.dumps(dict(paths=PATHS,weights=WEIGHTS,minima=steps),ensure_ascii=False,indent=2).encode()
    file=folder/"routes.json"
    if review:assert file.read_bytes()==log
    else:file.write_bytes(log)
    print(n,"certificates, 26 changes of frame, 52 unique minima")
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
