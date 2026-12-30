"""Two moving auxiliary coordinates for unpaired projective five-lists.

Uses the RE2 f90f802c source adapter and independent linear recheck. The
five-list comparison keeps all rows, with signs. The separate star verification
keeps all formal triangle endpoints and all exterior coordinates.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import json
import os
import sys
from unittest.mock import patch

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(c,d,s=1):
    for k,v in d.items():
        c[k]+=s*v


def trim(c):
    return {k:v for k,v in c.items() if v}


def omit(x,i):
    return x[:i]+x[i+1:]


def d(x):
    return {omit(x,i):(-1)**i for i in range(len(x))}


def boundary(a):
    t = Counter()
    for x,s in a.items():
        add(t,d(x),s)
    return trim(t)


def append(a,*letters):
    return {x+letters:s for x,s in a.items()}


def e(a,b):
    # Determinants of homogeneous columns. Constants and signs disappear.
    return tuple(sorted((a,b)))


def delta(q):
    a,b,c,z=q
    m = {e(z,b):1,e(c,a):1,e(z,a):-1,e(c,b):-1}
    n = {e(z,c):1,e(b,a):1,e(z,a):-1,e(c,b):-1}
    w=Counter()
    for i,r in m.items():
        for j,s in n.items():
            if i!=j:
                w[e(i,j)]+= (1 if i<j else -1)*r*s
    return trim(w)


def symbols(a):
    v=Counter()
    for q,s in a.items():
        add(v,delta(q),s)
    return trim(v)


def star(a):
    z=Counter()
    for x,s in a.items():
        for q,h in d(x).items():
            for j,u in delta(q).items():
                z[("P",x),("L",q),j]+=s*h*u
    return trim(z)


def triangles(chain,goal):
    assert not boundary(goal)
    assert boundary(chain)==goal
    bd=Counter()
    proof=[]
    for y,h in chain.items():
        assert len(y)==6 and len(set(y))==6
        # The last two coordinates are in different independent variables.
        assert all(t<10 for t in y[:4]) and y[4]>=10 and y[5] in (30,31)
        assert y[4]!=y[5]
        for x,s in d(y).items():
            assert not symbols(d(x))
            for q,a in d(x).items():
                p,b,l = ("P",x), ("H",y), ("L",q)
                z = -h*s*a
                proof.append([x,y,q,z])
                for j,u in delta(q).items():
                    bd[b,l,j]+=z*u
                    bd[p,l,j]-=z*u
                    bd[p,b,j]+=z*u
    assert trim(bd)==star(goal)
    return proof


def problem(double):
    # Coordinates 0..6 are infinity, 0, 1, x, y, x^2+3, x^2+5.
    # Label 10+i stands for u + shift(i). The terminal chain uses just u.
    # In a common frame these shifts translate each fixed list by -shift(i).
    faces=[]
    for j in range(1+int(double)):
        beta=(0,1,2,3,4,5+j)
        for i in range(5 if double else 6):
            faces.append((omit(beta,i),(-1)**(i+j),i))
    groups=[Counter(),Counter()]
    z,raw=Counter(),Counter()
    shifts={}
    for l,(alpha,c,i) in enumerate(faces):
        letter=10+l
        shifts[letter]=1009*(l+1)**2+37*(l+1)
        side=int(i>=(2 if double else 3))
        # T = sum d(alpha) u_i. Inject it into a chosen component.
        add(z,append(d(alpha),letter),c)
        add(groups[side],d(alpha),c)
        add(raw,append(d(alpha),letter,30+side),-c)
    z=trim(z)
    assert len(z)==5*len(faces) and not boundary(z)
    left,right=map(trim,groups)
    assert left=={k:-v for k,v in right.items()} and not boundary(left)
    assert len(left)==(12 if double else 9)
    if double:
        assert all(5 in q or 6 in q for q in left)
    assert boundary(raw)!=z
    relay=append(left,30,31)
    add(raw,relay,-1)
    raw=trim(raw)
    assert len(raw)==(62 if double else 39)
    return faces,shifts,z,raw,relay


P = 1_000_009_183
X = 85_469_387
Y = 2


def values(shifts):
    assert all(P%i for i in range(2,31624))
    assert (X**3-X+1-Y**2)%P==0
    v={0:None,1:0,2:1,3:X,4:Y,5:(X*X+3)%P,6:(X*X+5)%P,30:78123965,31:992840283}
    v.update({k:(4351753+s)%P for k,s in shifts.items()})
    assert len(set(v.values()))==len(v)
    return v


def orbit(x,v):
    # Specialization is used ONLY to exclude identifications. It never
    # supplies a positive equality over the elliptic function field.
    def det(i,j):
        a,b=v[i],v[j]
        return 1 if a is None else (-1 if b is None else a-b)
    def ratio(a,b,c,q):
        return det(q,b)*det(c,a)*pow(det(q,a)*det(c,b),-1,P)%P
    out=[]
    for u in permutations(x):
        a,b,c,p,q=u
        out.append((ratio(a,b,c,p),ratio(a,b,c,q)))
    assert len(set(out))==120,(x,len(set(out)))
    return min(out)


def distinct(xs,v):
    keys = [orbit(x,v) for x in xs]
    assert len(set(keys))==len(xs)
    return keys


def matrix(rows,cols):
    index={x:i for i,x in enumerate(rows)}
    return dict(rows=len(rows),columns=len(cols),
                entries=sorted([[index[x],j,v] for j,y in enumerate(cols)
                                for x,v in d(y).items() if x in index]))


def columns(m):
    return [dict((i,Fraction(a)) for i,k,a in m["entries"] if k==j)
            for j in range(m["columns"])]


def verify(m,b,c):
    cert=c["certificate"]
    z=columns(m)
    if cert["solution"] is not None:
        x=dict((j,Fraction(t)) for j,t in cert["solution"])
        w=Counter()
        for j,v in x.items():
            add(w,z[j],v)
        assert [w[i] for i in range(len(b))]==b
        return x
    y={i:Fraction(v) for i,v in cert["witness"]}
    assert all(not sum(y.get(i,0)*v for i,v in w.items()) for w in z)
    assert sum(y.get(i,0)*v for i,v in enumerate(b))
    return None

def run(double,file,replay):
    faces,shifts,z,raw,relay=problem(double)
    v=values(shifts)
    cols=list(raw)
    rows=sorted(set().union(*(d(y) for y in cols),z))
    rhs=[z.get(q,0) for q in rows]
    ext=[q for q in rows if q not in z]
    alpha=[q for q,s,i in faces]
    input_orbits=distinct(alpha,v)
    row_orbits=distinct(rows,v)
    proof=triangles(raw,z)
    packets=[append(d(a),10+i) for i,a in enumerate(alpha)]
    rr={q:i for i,q in enumerate(rows)}
    T=dict(rows=len(rows),columns=len(packets),
           entries=sorted([[rr[q],j,t] for j,f in enumerate(packets) for q,t in f.items()]))
    doc=dict(faces=faces,shifts=shifts,rows=rows,columns=cols,rhs=rhs,packets=T,
             fixed_keys=input_orbits,row_keys=row_orbits,triangles=proof,tests=[])
    prior=json.loads(file.read_bytes()) if replay else None
    print("double",double,"packets",len(faces),"rows",len(rows),"interior",len(z),
          "exterior",len(ext),"columns",len(cols),"triangles",len(proof),flush=True)
    for it,keep in enumerate([len(raw)-len(relay),len(raw)-1,len(raw)]):
        m=matrix(rows,cols[:keep])
        w=matrix(ext,cols[:keep])
        eq=[("rank",dict(matrix=m)),("rank",dict(matrix=w)),
            ("reduce",dict(S=m,T=T)),("solve",dict(matrix=m,rhs=rhs))]
        receipts=[]
        checks=[]
        for j,(op,args) in enumerate(eq):
            if replay:
                cert=prior["tests"][it]["receipts"][j]
            else:
                r=getattr(L,"linear_"+op)(**args,detail=True)
                assert r["verified"]
                cert=r["certificate"]
            with patch.dict(os.environ,ENCABULATOR_LINEAR="",ENCABULATOR_NATIVE=""):
                check=L.linear_check(**args,certificate=cert)
                assert check["verified"]
                checks.append(check["replay"])
                if op=="solve":
                    bad=deepcopy(cert)
                    values0=bad["certificate"]["solution" if it==2 else "witness"]
                    values0[0][1]=str(-Fraction(values0[0][1]))
                    try:
                        L.linear_check(**args,certificate=bad)
                    except ToolFailure as e:
                        assert e.code==Code.REJECTED
                    else:
                        raise AssertionError("incorrect sign accepted")
            receipts.append(cert)
        solution=verify(m,rhs,cert)
        rank,outer,red,dec=checks
        print("keep",keep,"rank",rank["rank"],"outside",outer["rank"],
              "residual",red["residual_dimension"], "hit",solution is not None,flush=True)
        assert rank["rank"]==keep and outer["rank"]==keep-int(it==2)
        assert red["residual_dimension"]==len(faces)-int(it==2) and red["reducible_targets"]==[]
        assert (solution is not None)==(it==2)
        if it==2:
            assert solution==dict(enumerate(raw.values()))
        dual=[]
        if it<2:
            # One interior and one exterior row already refute this menu.
            q=cols[-1][:-2]
            j0,=[y for y in cols[:len(z)] if y[:4]==q and y[-1]==30]
            dual=[rr[j0[:-1]],rr[q+(30,)]]
            assert sum(rhs[i] for i in dual) in (1,-1)
            assert all(sum(x.get(i,0) for i in dual)==0 for x in columns(m))
            assert sum(d(cols[-1]).get(rows[i],0) for i in dual) in (1,-1)
            assert all(any(rows[i] in d(y) for y in cols[:keep]) for i in range(len(rows)) if rhs[i])
        doc["tests"].append(dict(keep=keep,matrix=m,exterior=w,receipts=receipts,dual=dual))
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
    for b in (False,True):
        run(b,args.out/("two.json" if b else "one.json"),args.replay)
    print("complete","review" if args.replay else "solve")
