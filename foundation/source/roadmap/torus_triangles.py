"""A signed torus from diagonal projectivities. No auxiliary input files.

Each affine point is s^w t_i for a Laurent monomial in four independent
s variables. An ordered point list is recorded by the independent t indices
and the four exponents, with the point at infinity distinguished.
The exterior coefficients use actual Laurent prime coordinates.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
from unittest.mock import patch
from copy import deepcopy
import json
import os
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

Z=(0,)*4
INF=(-1,Z)


def scaled_add(c,d,a=1):
    for k,v in d.items():
        c[k]+=a*v


def trim(c):
    return {k:v for k,v in c.items() if v}


def diff(a,b):
    return tuple(i-j for i,j in zip(a,b,strict=True))


def omit(a,i):
    return a[:i]+a[i+1:]


def sign(order):
    return (-1)**sum(a>b for a,b in combinations(order,2))


def configs():
    for x in product(range(3),repeat=4):
        for perm in permutations(range(4)):
            v=list(x)
            labels=[]
            def current():
                return sum((n%3)*3**i for i,n in enumerate(v)),tuple(n//3 for n in v)
            labels.append(current())
            for j in perm:
                v[j]+=1
                labels.append(current())
            assert len({i for i,_ in labels})==5
            ids=[i for i,_ in labels]
            yield tuple(sorted(labels)),sign(perm)*sign(ids),tuple(w for _,w in labels),sign(perm)


# Polynomials in generic chart coordinates with integer coefficients.
# Identity checks below use actual products, including at the infinite point.
ONE={():1}


def mul(a,b):
    c=Counter()
    for i,x in a.items():
        for j,y in b.items():
            c[tuple(sorted(i+j))]+=x*y
    return trim(c)


def det(u,v):
    c=Counter(mul(u[0],v[1]))
    scaled_add(c,mul(u[1],v[0]),-1)
    return trim(c)


@lru_cache(None)
def model(n,infinite):
    # The first three entries go to infinity, 0, 1.
    x=([(ONE,{})] if infinite else [])+[({(i,):1},ONE) for i in range(n-int(infinite))]
    a,b,c=x[:3]
    coords=[(mul(det(v,b),det(c,a)), mul(det(v,a),det(c,b))) for v in x]
    assert coords[0][0] and not coords[0][1]
    assert not coords[1][0] and coords[1][1]
    assert coords[2][0]==coords[2][1] and coords[2][1]
    factor=mul(det(b,a),mul(det(c,a),det(c,b)))
    assert factor
    for i,j in combinations(range(n),2):
        assert det(coords[i],coords[j])==mul(det(x[i],x[j]),factor)
    return len(coords)-3


@lru_cache(None)
def bracket(x,y):
    # Units of k, including the sign of a determinant, are quotiented out.
    if INF in (x,y):
        assert x!=y
        return {}
    (i,a),(j,b)=sorted((x,y))
    assert i<j
    # z_j - z_i = s^b (t_j - s^(a-b)t_i)
    r={(0,k):v for k,v in enumerate(b) if v}
    r[1,i,j,diff(a,b)]=1
    return r


@lru_cache(None)
def symbol(q):
    a,b,c,z=q
    denom=Counter()
    scaled_add(denom,bracket(z,a))
    scaled_add(denom,bracket(c,b))
    m=Counter()
    n=Counter()
    for u,x,y in [(m,z,b),(m,c,a),(n,z,c),(n,b,a)]:
        scaled_add(u,bracket(x,y))
    for u in (m,n):
        scaled_add(u,denom,-1)
    w=Counter()
    for i,r in m.items():
        for j,s in n.items():
            if i!=j:
                w[tuple(sorted((i,j)))]+=(1 if i<j else -1)*r*s
    assert trim(w)
    return trim(m),trim(n),trim(w)


def canonical(q):
    a=next(b for i,b in q if i>=0)
    return tuple((i,diff(b,a)) if i>=0 else INF for i,b in q)


def pullback(field,q):
    # Position witness for the normalized expression for R(q).
    # All finite entries must differ by one common Laurent factor.
    d=dict(field)
    assert len(d)==len(field)
    assert model(len(field),INF in field) in (1,2,3)
    assert len(q)==4 and len(dict(q))==4
    x=tuple((i,d[i]) for i,_ in q)
    assert canonical(x)==canonical(q)
    assert symbol(x)==symbol(q)
    return tuple(field.index(a) for a in x)


def marker(q):
    # Coefficient in this binomial wedge in the three-point symbol is +/-1.
    # No other triple of this four-face can use both primes.
    a,b,c=q
    i,= [z for z in bracket(a,c) if z[0]==1]
    j,= [z for z in bracket(b,c) if z[0]==1]
    return tuple(sorted((i,j)))


def short_matrix():
    # Rows (P_i,P_j), (P_i,B_j), then four rows on (B_i,B_j).
    # Each row has been divided by the sign of its chosen triple marker.
    a=[[1,0,0,0,0,0],[-1,-1,0,0,0,0]]
    for i in range(4):
        a.append([0,(-1)**i]+[int(i==j) for j in range(4)])
    return a


def replay_linear(file,replay):
    a=short_matrix()
    rhs=[1,0,0,0,0,0]
    saved=json.loads(file.read_bytes()) if replay else None
    tests=[]
    for keep in [5,6]:
        m=dict(rows=6,columns=keep,entries=[[i,j,r[j]] for i,r in enumerate(a)
                                          for j in range(keep) if r[j]])
        for op,kwargs in [("rank",dict(matrix=m)),("solve",dict(matrix=m,rhs=rhs))]:
            if replay:
                cert=saved[len(tests)]["certificate"]
            else:
                r=getattr(L,"linear_"+op)(**kwargs,detail=True)
                assert r["verified"]
                cert=r["certificate"]
            with patch.dict(os.environ,ENCABULATOR_LINEAR="",ENCABULATOR_NATIVE=""):
                check=L.linear_check(**kwargs,certificate=cert)
                assert check["verified"]
                if op=="rank":
                    assert check["replay"]["rank"]==keep
                else:
                    v=cert["certificate"]
                    if keep==6:
                        x={i:Fraction(c) for i,c in v["solution"]}
                        assert list(map(x.get,range(6)))==[1,-1,1,-1,1,-1]
                    else:
                        y={i:Fraction(c) for i,c in v["witness"]}
                        assert y[0]!=0
                        assert all(sum(y.get(i,0)*r[j] for i,r in enumerate(a))==0 for j in range(keep))
                    bad=deepcopy(cert)
                    vals=bad["certificate"]["solution" if keep==6 else "witness"]
                    vals[0][1]=str(-Fraction(vals[0][1]))
                    try:
                        L.linear_check(**kwargs,certificate=bad)
                    except ToolFailure as e:
                        assert e.code==Code.REJECTED
                    else:
                        raise AssertionError("altered sign accepted")
            tests.append(dict(input=kwargs,certificate=cert))
    dump(file,tests,replay)


def dump(file,doc,replay):
    data=json.dumps(doc,separators=(",",":"),sort_keys=True).encode()
    if replay:
        assert file.read_bytes()==data
    else:
        file.write_bytes(data)

def run(folder,replay):
    replay_linear(folder/"local.json",replay)
    fields=[]
    paired=defaultdict(list)
    words=Counter()
    for q,r,labels,o in configs():
        bar=tuple(diff(b,a) for a,b in zip(labels,labels[1:]))
        if all(any(v) for v in bar):
            words[bar]+=o
        i=len(fields)
        fields.extend([q,(INF,)+q])
        for h in range(5):
            f=omit(q,h)
            paired[tuple(x for x,_ in f)].append((i,r*(-1)**h,f))
    unit=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
    assert dict(words)=={tuple(unit[i] for i in p):sign(p) for p in permutations(range(4))}
    assert len(fields)==3888 and len(paired)==4860
    assert len(set(tuple(dict(f)) for f in fields))==len(fields)
    # The field identifier of a C vertex is the ordered normalized triple.
    lines={}
    support={}
    def line(t):
        k=canonical(t)
        ids=tuple(dict(k))
        if k not in lines:
            assert ids not in support
            support[ids]=k
            lines[k]=len(fields)
            fields.append(k)
        return lines[k]
    lhs=Counter()
    rhs=Counter()
    allrows=set()
    counts=Counter()
    triangles=[]
    private=set()
    orbits=Counter()
    def edge(a,b,q,scale,dst):
        assert a!=b
        x,y=sorted((a,b))
        for key,v in symbol(q)[2].items():
            dst[x,y,key]+=(1 if a<b else -1)*v*scale
            allrows.add((x,y,key))
    def tri(a,b,c,q,r):
        ids=[a,b,c]
        pos=[pullback(fields[j],q) for j in ids]
        triangles.append((ids,q,pos,r))
        for u,v in [(a,b),(b,c),(c,a)]:
            edge(u,v,q,r,lhs)
        counts["memberships"]+=3
        return {(min(u,v),max(u,v)):((1 if u<v else -1),symbol(q)[2])
                for u,v in [(a,b),(b,c),(c,a)]}
    for _,pair in sorted(paired.items()):
        (i,r,q),(j,w,s)=sorted(pair)
        assert i<j and r==-w and canonical(q)==canonical(s)
        assert symbol(q)==symbol(s)
        shift=diff(q[0][1],s[0][1])
        orbits[shift]+=1
        edge(i,j,q,r,rhs)
        B=i+1
        D=j+1
        cols=[tri(i,j,D,q,r),tri(i,B,D,q,-r)]
        ms=[]
        check=Counter()
        for h in range(4):
            t=omit(q,h)
            a=(INF,)+t
            k=line(a)
            col=tri(B,D,k,a,r*(-1)**h)
            cols.append(col)
            m=marker(t)
            v=symbol(a)[2][m]
            assert abs(v)==1
            ms.append((m,v))
            scaled_add(check,symbol(a)[2],(-1)**h)
        assert trim(check)==symbol(q)[2]
        pivots=[(i,j,*ms[0]),(i,D,*ms[0])]+[(B,D,*m) for m in ms]
        here=[]
        for a,b,m,v in pivots:
            key=(a,b,m)
            assert a<b and key not in private
            private.add(key)
            row=[]
            for col in cols:
                z,series=col.get((a,b),(0,{}))
                row.append(z*series.get(m,0)*v)
            here.append(row)
        assert here==short_matrix()
        counts["scaled_rhs_"+str(r)]+=1
    assert len(triangles)==len(private)==29160
    assert trim(lhs)==trim(rhs)
    for k in private:
        # Private pivots are either a starting edge, an off-diagonal
        # prism edge, or an edge of two distinct lifted fields.
        assert k in allrows and k[0]//2!=k[1]//2 and k[1]<3888
    assert counts["memberships"]==87480
    # Geometric controls. Moving one point out of the common scale
    # spoils the containment witness. An unrelated chart omits a label.
    (a,b,d),q,_,r=triangles[0]
    bad=list(fields[a])
    j=bad.index(q[0])
    bad[j]=(q[0][0],tuple(v+int(i==0) for i,v in enumerate(q[0][1])))
    other=next(f for f in fields[:3888:2] if not set(dict(q)).issubset(dict(f)))
    for f in (tuple(bad),other):
        try:
            pullback(f,q)
        except (KeyError,AssertionError):
            counts["rejected_charts"]+=1
        else:
            raise AssertionError("incorrect chart accepted")
    # Removing a face really leaves a residual in the expanded rows.
    (a,b,c),q,_,r=triangles[-1]
    for i,j in [(a,b),(b,c),(c,a)]:
        edge(i,j,q,-r,lhs)
    assert trim(lhs)!=trim(rhs)
    counts["missing_residual"]=sum(lhs[k]!=rhs[k] for k in allrows)
    summary=dict(vertices=(len(fields)-len(lines))//2,lines=len(lines),edges=len(paired),
                 triangles=len(triangles),memberships=counts["memberships"],
                 surviving_words=len(words),scaled_rhs=[counts["scaled_rhs_"+str(v)] for v in [-1,1]],
                 scale_histogram=sorted(orbits.items()),full_rows=len(allrows),
                 rhs_rows=len(trim(rhs)),private_rank=len(private),rejected=counts["rejected_charts"],
                 missing_residual=counts["missing_residual"])
    dump(folder/"torus.json",dict(fields=fields,triangles=triangles,summary=summary),replay)
    print(summary,flush=True)
    print("complete","review" if replay else "solve",flush=True)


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
