"""Dimensions for the word minimum and the two small obstructions.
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

def columns(rows):
    vv=defaultdict(dict)
    for i,r in enumerate(rows):
        for j,n in r.items():
            if n:vv[j][i]=n
    return [vv[i] for i in sorted(vv)]
def rowaug(D,m):
    res=[Counter() for _ in range(m)]
    for j,d in enumerate(D):
        for (i,g),v in d.items():res[i][j]+=v
    return res
def cycle_tests(file,put):
    data=C.load(file)
    G=[C.red(*map(C.Q,t)) for t in data['G']]
    F=list(map(C.decode,data['F']))
    D=[C.fox(G,w) for w in data['R']]
    m=len(G);n=data['previous']
    val=[C.omega(f).get((2,3),0) for f in F]
    rhs={i:k for i,k in enumerate(val) if k}
    for size in [n,n+1]:
        a=columns(rowaug(D[:size],m))
        solve(file+str(size),range(m),a,rhs,size>n,put)
        rank(file+str(size),range(m),a,(4 if m==5 else 9)+int(size>n),put)
    print(file,m,n,len(rhs))
def stress(put):
    _,G,F,_,R,_=C.read_stress()
    D=[C.fox(G,w) for w in R]
    X,Y=C.matrix_data(D,F)
    X,Y=map(columns,(X,Y))
    print("old and valuation",len(X),len(Y))
    rank("old",range(96),X,36,put)
    def independent(base,more):
        piv=base.copy()
        for v in sorted(more,key=lambda z:(len(z),sum(map(abs,z.values())))):
            if len(piv)>=92:break
            if C.rank(piv+[v])>len(piv):piv.append(v)
        return piv
    rank("valuation",range(96),independent([],Y),92,put)
    rank("combined",range(96),independent(X,Y),92,put)
    D2=D+[C.fox(G,w) for w in C.load('solution')['words'][:-1]]
    hard=sorted(i for i,n in Counter(i for d in D for i,g in d).items() if n==4)
    ext=columns([a for i,a in enumerate(rowaug(D2,len(G))) if i in hard])
    rank('bridges',range(96),ext,92,put)
    print('bridges',len(ext))
def units(put):
    P=(2,3,11,13,23,29,233)
    rows=list(combinations(P,2))
    E=C.load("changes")['steinberg']
    vec=[C.omega({(None,Fraction(0),Fraction(1),Fraction(a,b)):1}) for a,b,n,d in E]
    assert all(set(v)<=set(rows) for v in vec)
    rank('unit19',rows,vec,19,put)
    target=combine(*[(Fraction(n,d),v) for (a,b,n,d),v in zip(E,vec)])
    assert len(target)==19
    solve('unit19',rows,vec,target,True,put)
    solve('unit18',rows,vec[1:],target,False,put)
    print('unit span',len(vec),'terms',len(target))
def run(folder,review):
    n=0
    def put(tag,op,task):
        nonlocal n
        n+=1
        return proof(tag,op,task,folder,review)
    cycle_tests("obstruction",put)
    cycle_tests("trivalent",put)
    units(put)
    stress(put)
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
    args.out=args.out.resolve()
    here=Path(__file__).parent.resolve()
    os.chdir(here)
    sys.path.insert(0,str(here))
    import check56 as C
    run(args.out,args.replay)
