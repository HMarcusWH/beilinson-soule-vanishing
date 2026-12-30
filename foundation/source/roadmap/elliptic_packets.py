"""An elliptic four-torus with a nonzero terminal packet in the fixed frame.
The independent variable labels permit a prescribed two-letter menu.
"""
from argparse import ArgumentParser
from copy import deepcopy
from fractions import Fraction
from functools import lru_cache
from unittest.mock import patch
import os,json
from collections import Counter
from itertools import permutations,combinations
from math import gcd,prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from unpaired_faces import boundary,add,d,append,trim,P,X,Y,orbit,distinct,verify
S=(3,5,7,11)
BASE=[X,Y,X,Y]
D=[2,3,2,3]
s=[(x+c)%P for x,c in zip(BASE,S)]
def val(i):return prod(s[j] for j in range(4) if (1<<j)&i)%P
v={i:val(i) for i in range(16)}
v[-1]=None
v[-2]=0
v[30]=4351753
v[31]=78123965
v.update({32+i:v[30]*pow(s[i],-1,P)%P for i in range(4)})
def sign(order):
    return (-1)**sum(a>b for a,b in combinations(order,2))
def path(o):
    return tuple(sum(1<<j for j in o[:n]) for n in range(len(o)+1))
def trans(i,q):return tuple(j if j<0 else j+(1<<i) for j in q)
def bdy(y):
    c=Counter()
    for r,k in d(y).items():
        if 32<=r[-1]<36:
            r=trans(r[-1]-32,r[:-1])+(30,)
        c[r]+=k
    return trim(c)
def build(p):
    z={path(o):sign(o) for o in permutations(range(4))}
    c=boundary(z)
    assert len(c)==48
    b=[]
    m=Counter()
    for i in range(4):
        t={path(o):sign((i,)+o) for o in permutations([j for j in range(4) if j!=i])}
        w=boundary({(p,)+q:r for q,r in t.items()})
        assert not boundary(w)
        b.append(w)
        add(m,append(w,30,31))
        add(m,append(w,32+i,31),-1)
    m=trim(m)
    goal=append(c,30)
    r=Counter()
    rows=set()
    for j,k in m.items():
        add(r,bdy(j),k)
        rows.update(bdy(j))
    assert trim(r)==goal
    return z,c,b,m,sorted(rows)

# Q[U,V]/(V^2-U^3+U-1) reduced modulo P. Norm to F_P[U].
# Each norm checked below retains the full degree on reduction.
def plus(a,b,t=1):
    w=[((a[i] if i<len(a) else 0)+t*(b[i] if i<len(b) else 0))%P
       for i in range(max(len(a),len(b)))]
    while w and not w[-1]:w.pop()
    return w


def mul(a,b):
    if not a or not b:return []
    w=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            w[i+j]=(w[i+j]+x*y)%P
    return w


def coprime(a,b):
    while b:
        while len(a)>=len(b):
            a=plus(a,[0]*(len(a)-len(b))+b,-a[-1]*pow(b[-1],-1,P))
        a,b=b,a
    return len(a)==1


def norm(mask):
    h=[1,P-1,0,1]
    a,b=[1],[]
    n=0
    for j in range(4):
        if not (1<<j)&mask:continue
        n+=D[j]
        if j%2==0:
            a,b=mul(a,[S[j],1]),mul(b,[S[j],1])
        else:
            a,b=plus(mul(a,[S[j]]),mul(b,h)),plus(a,mul(b,[S[j]]))
    a=plus(a,[1],-1)
    m=plus(mul(a,a),mul(h,mul(b,b)),-1)
    assert len(m)==n+1
    return m


def geometry(z,rows):
    assert all(P%i for i in range(2,31624))
    assert (X**3-X+1-Y**2)%P==0 and len(set(v.values()))==len(v)
    norms={m:norm(m) for m in range(1,16)}
    pairs=[(i,j) for i,j in combinations(range(1,16),2) if not i&j]
    assert len(pairs)==25
    assert all(coprime(norms[i],norms[j]) for i,j in pairs)
    seen=Counter()
    for a,r in z.items():
        key=orbit(a,v)
        reverse=tuple(15-i for i in reversed(a))
        assert z[reverse]==r and key==orbit(reverse,v)
        seen[key]+=r
        degrees=[]
        for i in range(5):
            q=a[:i]+a[i+1:]
            x,y,t=[len(norms[j-h])-1 for h,j in zip(q,q[1:])]
            degrees.append(x+2*y+t)
        assert gcd(*degrees)==1
    assert len(seen)==12 and sorted(seen.values())==[-2]*6+[2]*6
    return sorted(seen.items()),distinct(rows,v)


# Each finite nonzero label is a Laurent monomial, ordered by exponent.
def power(i):
    if i<0:return i
    if i<16:
        return tuple(int(bool((1<<j)&i)) for j in range(4))+(0,0)
    assert i in range(30,36)
    return tuple(-int(j==i-32) for j in range(4))+(int(i!=31),int(i==31))


def diff(a,b):
    return tuple(i-j for i,j in zip(a,b,strict=True))


@lru_cache(None)
def tag(a):
    x=next(power(j) for j in a if j>=0)
    return tuple(j if j<0 else diff(power(j),x) for j in a)


@lru_cache(None)
def bracket(i,j):
    assert i!=j
    if -1 in (i,j):return {}
    x,y=sorted((power(k) for k in (i,j) if k>=0)) if -2 not in (i,j) else (power(max(i,j)),None)
    r={(0,k):t for k,t in enumerate(x) if t}
    if y is not None:r[1,diff(y,x)]=1
    return r


@lru_cache(None)
def delta(q):
    a,b,c,z=q
    m,n=Counter(),Counter()
    for x in (m,n):
        add(x,bracket(z,a),-1)
        add(x,bracket(c,b),-1)
    for j,u,w in [(m,z,b),(m,c,a),(n,z,c),(n,b,a)]:
        add(j,bracket(u,w))
    r=Counter()
    for i,t in m.items():
        for j,h in n.items():
            if i!=j:r[tuple(sorted((i,j)))]+=(t*h if i<j else -t*h)
    return trim(r)


def stars(m,goal):
    # The boundary of every individual star is checked before global addition.
    lhs=Counter()
    rhs=Counter()
    count=0
    for y,k in m.items():
        assert len(y)==6 and len(set(y))==6
        assert max(y[:4])<16 and y[-2]>=30 and y[-2]!=31 and y[-1]==31
        for a,b in d(y).items():
            f=Counter()
            for q,h in d(a).items():
                w=delta(q)
                add(f,w,h)
                r=-k*h*b
                for i,j in w.items():
                    lhs[6,tag(y),4,tag(q),i]+=r*j
                    lhs[5,tag(a),4,tag(q),i]-=r*j
                    lhs[5,tag(a),6,tag(y),i]+=r*j
                count+=1
            assert not trim(f)
    for a,k in goal.items():
        for q,h in d(a).items():
            for i,j in delta(q).items():
                rhs[5,tag(a),4,tag(q),i]+=k*h*j
    assert trim(lhs)==trim(rhs)
    return count,len(trim(rhs))


def matrix(rows,cols):
    r={a:i for i,a in enumerate(rows)}
    return dict(rows=len(rows),columns=len(cols),entries=sorted(
        [[r[x],j,v] for j,f in enumerate(cols) for x,v in bdy(f).items() if x in r]))


def data():
    z,c,b1,m1,r1=build(-1)
    _,_,b2,m2,r2=build(-2)
    assert len(m1)==len(m2)==120 and len(r1)==len(r2)==384
    cols=list(m1)+[q for q in m2 if q not in m1]
    rows=sorted(set(r1+r2))
    goal=append(c,30)
    keys=geometry(z,rows)
    s1,s2=stars(m1,goal),stars(m2,goal)
    assert s1==s2
    print("elliptic",len(z),len(keys[0]),"terminal",len(goal),"each",len(m1),len(r1),
          "combined",len(cols),len(rows),"triangles and exterior",s1)
    return z,goal,m1,m2,cols,rows,keys

def run(file,replay):
    z,goal,m1,m2,cols,rows,keys=data()
    common=set(m1)&set(m2)
    assert len(common)==48 and all(m1[x]==m2[x] for x in common)
    ext=[q for q in rows if q not in goal]
    rhs=[goal.get(q,0) for q in rows]
    seed=next(q for q in cols if q in common)
    before=next(q for q in reversed(m1) if q not in m2)
    after=next(q for q in reversed(m2) if q not in m1)
    doc=dict(fixed=list(z.items()),coordinates=keys,labels=list(v.items()),rows=rows,rhs=rhs,
             columns=cols,solution1=[m1.get(x,0) for x in cols],solution2=[m2.get(x,0) for x in cols],
             tests=[])
    prior=json.loads(file.read_bytes()) if replay else None
    samples=[(list(m1)[:-1],119,119),(list(m1),120,119),(list(m2),120,119),
             ([q for q in cols if q not in common],143,143),
             ([q for q in cols if q!=seed],190,190),
             ([q for q in cols if q not in (before,after)],190,190),
             ([q for q in cols if q!=before],191,190),(cols,191,190)]
    for it,(chosen,r,t) in enumerate(samples):
        m=matrix(rows,chosen)
        w=matrix(ext,chosen)
        results=[]
        receipts=[]
        for j,(op,kwargs) in enumerate([("rank",dict(matrix=m)),("rank",dict(matrix=w)),
                                       ("solve",dict(matrix=m,rhs=rhs))]):
            if replay:
                cert=prior["tests"][it]["receipts"][j]
            else:
                rep=getattr(L,"linear_"+op)(**kwargs,detail=True)
                assert rep["verified"]
                cert=rep["certificate"]
            with patch.dict(os.environ,ENCABULATOR_LINEAR="",ENCABULATOR_NATIVE=""):
                check=L.linear_check(**kwargs,certificate=cert)
                assert check["verified"]
                if op=="solve":
                    neg=deepcopy(cert)
                    vals=neg["certificate"]["solution" if r>t else "witness"]
                    vals[0][1]=str(-Fraction(vals[0][1]))
                    if len(vals)==1 and r==t:
                        # Negating a one-entry separator is another separator.
                        assert L.linear_check(**kwargs,certificate=neg)["verified"]
                        vals[0][0]=m["entries"][0][0]
                        print("single dual rescaling accepted, testing changed row")
                    try:
                        L.linear_check(**kwargs,certificate=neg)
                    except ToolFailure as e:
                        assert e.code==Code.REJECTED
                    else:
                        raise AssertionError("incorrect witness accepted")
                else:
                    results.append(check["replay"]["rank"])
            receipts.append(cert)
        solution=verify(m,rhs,cert)
        assert results==[r,t] and (solution is not None)==(r>t)
        if solution is not None:
            e=chosen.index(before) if before in chosen else None
            a=0 if e is None else solution.get(e,0)/m1[before]
            assert all(solution.get(i,0)==a*m1.get(q,0)+(1-a)*m2.get(q,0)
                       for i,q in enumerate(chosen))
        print("chosen",len(chosen),"ranks",r,t,"solution" if solution is not None else "separator",
              len(solution) if solution is not None else len(cert["certificate"]["witness"]))
        doc["tests"].append(dict(positions=[cols.index(y) for y in chosen],
                                 matrix=m,exterior=w,receipts=receipts))
    blob=json.dumps(doc,sort_keys=True,separators=(",",":")).encode()
    if replay:
        assert file.read_bytes()==blob
    else:
        file.write_bytes(blob)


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
    run(args.out/"elliptic.json",args.replay)
    print("complete","review" if args.replay else "solve")
