"""Marked switches realized on a common plane blowup with a distinguished point.

Ordinary signed marked chains. No projective or numerical quotient is taken.
All operations on the Picard lattice are integral. The incidence and the
restriction to a subcollection are separate from geometric realization.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from copy import deepcopy
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json
import os
import sys
from unittest.mock import patch

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(*a):
    return tuple(map(sum, zip(*a, strict=True)))


def neg(a):
    return tuple(-x for x in a)


def cup(x,y):
    return x[0]*y[0]-sum(a*b for a,b in zip(x[1:],y[1:],strict=True))


def omit(a,i):
    return a[:i]+a[i+1:]


def planes(n):
    h=(1,)+(0,)*n
    e=tuple((0,)+tuple(-int(i==j) for j in range(n)) for i in range(n))
    k=(3,)+(1,)*n
    assert 4<=n<=8
    seen={h:tuple(sorted(e))}
    todo=[h]
    while todo:
        b=todo.pop()
        for a in combinations(seen[b],3):
            line=add(b,b,*(neg(x) for x in a))
            assert cup(line,line)==1 and cup(line,k)==3 and line[0]>0
            c=set(seen[b])-set(a)
            c.update(add(b,neg(x),neg(y)) for x,y in combinations(a,2))
            assert len(c)==n
            data=tuple(sorted(c))
            if line in seen:
                assert data==seen[line]
            else:
                seen[line]=data
                todo.append(line)
    assert len(seen)=={4:5,5:16,6:72,7:576,8:17280}[n]
    return dict(sorted(seen.items())),h,e


def chart(frames,avoid):
    selected={b:y for b,y in frames.items() if not set(y).intersection(avoid)}
    names=list(selected)
    at={b:i for i,b in enumerate(names)}
    points={b:{add(b,neg(x)):x for x in y} for b,y in selected.items()}
    edge={}
    for b,a in points.items():
        local={}
        for t in combinations(sorted(a),3):
            b1=add(*t,neg(b))
            if b1 in selected:
                # The common rulings retain their actual residual pairs.
                assert points[b1].keys() & a.keys()==set(t)
                local[t]=at[b1]
        edge[at[b]]=local
    col={}
    for i,local in edge.items():
        for t,j in local.items():
            assert edge[j][t]==i and i!=j
            if i<j:
                col[i,j]=t
    pairs=sorted(col)
    idx={e:i for i,e in enumerate(pairs)}
    rho=[]
    for i,j in pairs:
        t=col[i,j]
        rho.append({(v,omit(t,k)):s*(-1)**k for v,s in [(i,1),(j,-1)] for k in range(3)})
    faces=[]
    theta=[]
    for b,a in points.items():
        i=at[b]
        for q in combinations(sorted(a),4):
            j=[edge[i].get(omit(q,k),-1) for k in range(4)]
            if min(j)<=i:
                continue
            # Five vertices, each labelled by the one absent ruling.
            fifth=add(*q,neg(b),neg(b)) # 2H - sum e
            labels=q+(fifth,)
            verts=j+[i]
            assert len(set(verts))==5 and len(set(labels))==5
            w={}
            for r,s in combinations(range(5),2):
                t=tuple(u for k,u in enumerate(labels) if k not in (r,s))
                x,y=verts[r],verts[s]
                inv=sum(u>v for u,v in combinations(t,2))
                sign=(-1)**(r+s-1+inv)
                if x>y:
                    x,y,sign=y,x,-sign
                assert col[x,y]==tuple(sorted(t))
                w[idx[x,y]]=sign
            assert len(w)==10
            faces.append(tuple(sorted(verts)))
            theta.append(w)
    assert len(set(faces))==len(faces)
    for w in theta:
        z=Counter()
        for j,c in w.items():
            for a,x in rho[j].items():
                z[a]+=c*x
        assert not any(z.values())
    rows=sorted({a for y in rho for a in y})
    return names,points,pairs,col,rho,rows,theta,faces


def rmod2(a):
    at={k:i for i,k in enumerate(sorted(set().union(*a)))}
    base={}
    for c in a:
        x=sum(1<<at[i] for i in c)
        while x:
            t=x.bit_length()
            if t not in base:
                base[t]=x
                break
            x^=base[t]
    return len(base)


def lines(h,e,blocks):
    return {add(h,neg(e[i]),neg(e[j])) for i,j in blocks}


def matrix(rows,cols):
    index={x:i for i,x in enumerate(rows)}
    return dict(rows=len(rows),columns=len(cols),entries=sorted(
        [[index[x],j,v] for j,y in enumerate(cols) for x,v in y.items() if v]))


def data(rho,rows,theta):
    return dict(J=matrix(rows,rho),S=matrix(range(len(rho)),theta))


def apply(cols,w):
    c=Counter()
    for j,x in w.items():
        for r,y in cols[j].items():
            c[r]+=x*y
    return {i:x for i,x in c.items() if x}


def cone_coefficients(a,rhs):
    # Lexicographic height on plane classes. All comparisons are integral.
    names,pts,pairs,col,rho,rows,T,faces=a
    assert not apply(rho,rhs)
    at={f:i for i,f in enumerate(faces)}
    b=Counter(rhs)
    c=Counter()
    visits=0
    for v in reversed(range(len(names))):
        incident=[i for i in b if b[i] and v in pairs[i]]
        if not incident:
            continue
        assert all(pairs[i][1]==v for i in incident)
        visits+=1
        H=names[v]
        t={i:col[pairs[i]] for i in incident}
        a=max({x for tri in t.values() for x in tri},key=lambda x:pts[H][x])
        for i in incident:
            if a in t[i]:
                continue
            assert b[i]!=0
            q=t[i]+(a,)
            others=[names.index(add(*omit(q,j),neg(H))) for j in range(4)]
            assert max(others)<v
            f=at[tuple(sorted([v]+others))]
            scale=b[i]*T[f][i]
            c[f]+=scale
            for j,x in T[f].items():
                b[j]-=scale*x
            assert b[i]==0
        assert all(not x or max(pairs[i])<v for i,x in b.items())
    c={i:x for i,x in c.items() if x}
    assert not any(b.values()) and apply(T,c)==rhs
    return c,visits


def prune(full,sub,avoid):
    names,pts,pairs,col,rho,rows,T,faces=full
    good,_,kept,_,_,_,K,ff=sub
    ind={names.index(h):i for i,h in enumerate(good)}
    lookup={e:i for i,e in enumerate(kept)}
    p={i:lookup[ind[u],ind[v]] for i,(u,v) in enumerate(pairs) if u in ind and v in ind}
    assert set(p.values())==set(range(len(kept)))
    assert all(sub[3][kept[j]]==col[pairs[i]] for i,j in p.items())
    # If two marks share a fibre, label the fibre by the line through z.
    def fibre(b,x):
        e=pts[b][x]
        q=[l for l in avoid if cup(b,l)==1 and cup(e,l)==1]
        assert len(q)<=1
        return (0,q[0]) if q else (1,x)
    delta=[]
    for u,v in kept:
        t=sub[3][u,v]
        d={}
        for i,r in [(u,1),(v,-1)]:
            triple=tuple(fibre(good[i],x) for x in t)
            assert len(set(triple))==3
            d[i,tuple(sorted(triple))]=r*(-1)**sum(x>y for x,y in combinations(triple,2))
        delta.append(d)
    image=[]
    survived=0
    for w,f in zip(T,faces,strict=True):
        t={p[j]:x for j,x in w.items() if j in p}
        image.append(t)
        if all(v in ind for v in f):
            z=K[ff.index(tuple(ind[v] for v in f))]
            assert t==z
            survived+=1
        else:
            assert not apply(delta,t)
    assert survived==len(K)
    return p,image,delta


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
        bad[key]["entries"][0][-1]*=-1
        try:
            L.linear_check(**bad,certificate=cert)
        except ToolFailure as e:
            assert e.code==Code.REJECTED
        else:
            raise AssertionError("altered sign accepted")
    return dict(certificate=cert,task=task,replay=replay["replay"])


def run(n,folder,review):
    models,h,e=planes(n)
    full=chart(models,set())
    for i in range(n//2+1):
        block=[(2*j,2*j+1) for j in range(i)]
        avoid=lines(h,e,block)
        sub=chart(models,avoid)
        names,_,pairs,col,rho,rows,T,faces=sub
        p,image,delta=prune(full,sub,avoid)
        if not pairs:
            assert not T and not rho
            continue
        path=folder/("case-%s-%s.json"%(n,i))
        prior=json.loads(path.read_bytes()) if review else {}
        gap=receipt(data(rho,rows,T),"gap",prior.get("gap"))
        d=gap["replay"]["gap"]
        assert d==int(n==6 and i==3)
        assert d==len(pairs)-rmod2(rho)-rmod2(T)
        print(n,i,len(names),len(pairs),len(rows),len(T),len(pairs)-rmod2(rho),
              rmod2(T),d,"restricted",dict(Counter(map(len,image))),flush=True)
        doc=dict(gap=gap,planes=names,edges=pairs,rulings=[col[t] for t in pairs],
                 faces=faces,indices=sorted(p.items()),projection=image,
                 complete=full[6],delta=[sorted(c.items()) for c in delta])
        if d:
            vectors=gap["certificate"]["certificate"]["J"]["kernel"]["vectors"]
            y,=vectors
            y={j:int(x) for j,x in y}
            assert Counter(y.values())=={1:48,-1:48}
            assert not apply(rho,y) and not apply(delta,y)
            lift={i:y[j] for i,j in p.items()}
            a,v=cone_coefficients(full,lift)
            assert apply(image,a)==y
            print("exception: cone support",len(a),"visits",v,"coefficient counts",dict(Counter(a.values())),flush=True)
            task=dict(matrix=matrix(range(len(full[2])),full[6]),rhs=[lift.get(j,0) for j in range(len(full[2]))])
            proof=receipt(task,"solve",prior.get("solve"))
            x={j:Fraction(c) for j,c in proof["certificate"]["certificate"]["solution"]}
            assert apply(full[6],x)==lift and apply(image,x)==y
            assert len(a)==len(x)==40 and sum(bool(image[j]) for j in x)==32
            assert sum(bool(image[j]) for j in a)==32
            print("full support",len(x),"visible",sum(bool(image[j]) for j in x),flush=True)
            doc.update(cone=a,visits=v,solve=proof)
        blob=json.dumps(doc,sort_keys=True,separators=(",",":")).encode()
        if review:
            assert blob==path.read_bytes()
        else:
            path.write_bytes(blob)


def free_complement(cols,N):
    piv={}
    for c in cols:
        x=sum(1<<j for j in c)
        while x:
            t=x.bit_length()-1
            if t not in piv:
                piv[t]=x
                break
            x^=piv[t]
    return [j for j in range(N) if j not in piv]


def condense(cols,limit=96):
    # Row-coherent unit pivot elimination over the integers.
    # A deleted variable is recovered in reverse order from its pivot row.
    import heapq
    a=defaultdict(dict)
    t={j:dict(c) for j,c in enumerate(cols)}
    for j,c in t.items():
        for i,v in c.items():
            a[i][j]=v
    queue=[(len(v),i) for i,v in a.items()]
    heapq.heapify(queue)
    trans=[]
    while queue and len(t)>limit:
        n,i=heapq.heappop(queue)
        if i not in a or n!=len(a[i]) or n==0:
            continue
        _,j=min(((len(t[j]),j) for j,v in a[i].items() if abs(v)==1),default=(0,None))
        if j is None:
            continue
        d=a[i][j]
        expr={u:-d*x for u,x in a[i].items() if u!=j}
        trans.append([j,sorted(expr.items())])
        for r,v in list(t[j].items()):
            del a[r][j]
            if r==i:
                for u in expr:
                    del t[u][i]
                del a[i]
                continue
            for u,x in expr.items():
                z=a[r].get(u,0)+x*v
                if z:
                    a[r][u]=t[u][r]=z
                else:
                    a[r].pop(u,None)
                    t[u].pop(r,None)
            heapq.heappush(queue,(len(a[r]),r))
        del t[j]
    return trans,sorted(t),matrix(sorted(i for i,v in a.items() if v),[t[j] for j in sorted(t)])


def expand(trans,indices,w):
    b=Counter({indices[j]:x for j,x in w.items()})
    for j,r in reversed(trans):
        b[j]=sum(c*b[u] for u,c in r)
    return {j:x for j,x in b.items() if x}

def seven(folder,review):
    models,h,e=planes(7)
    for i in range(4):
        block=[(2*j,2*j+1) for j in range(i)]
        avoid=lines(h,e,block)
        sub=chart(models,avoid)
        names,_,pairs,_,rho,rows,T,_=sub
        r,t=rmod2(rho),rmod2(T)
        assert r+t==len(pairs)
        print(7,i,len(names),len(pairs),len(rows),len(T),r,t,"exact by binary minors",flush=True)
    # The fourth concurrent class has degree three with a double point at index 6.
    avoid.add((3,1,1,1,1,1,1,2))
    names,pts,pairs,col,rho,rows,T,faces=chart(models,avoid)
    path=folder/"case-7-4.json"
    prior=json.loads(path.read_bytes()) if review else {}
    steps,indices,res=condense(T)
    u=receipt(dict(matrix=res),"rank",prior.get("theta"))
    rank=u["replay"]["rank"]+len(steps)
    vv=u["certificate"]["certificate"]["kernel"]["vectors"]
    assert len(vv)==24
    for v0 in vv:
        c0=expand(steps,indices,{j:Fraction(a) for j,a in v0})
        assert not apply(T,c0)
    f=free_complement(T,len(rho))
    assert rank==len(pairs)-len(f)==744
    trans,g,B=condense([rho[j] for j in f])
    assert len(trans)==2520
    v=receipt(dict(matrix=B),"rank",prior.get("last"))
    assert v["replay"]["rank"]==95
    m,h6,e6=planes(6)
    small=chart(m,lines(h6,e6,block))
    assert matrix(small[5],small[4])==B
    w,=v["certificate"]["certificate"]["kernel"]["vectors"]
    w={j:int(x) for j,x in w}
    b={f[j]:a for j,a in expand(trans,g,w).items()}
    assert Counter(b.values())=={1:48,-1:48} and not apply(rho,b)
    # Verify the exact smaller panel, indices, signs and projection.
    at={a:i for i,a in enumerate(names)}
    incl=[at[x+(0,)] for x in small[0]]
    ind={q:i for i,q in enumerate(pairs)}
    inj=[ind[incl[i],incl[j]] for i,j in small[2]]
    for j,p in enumerate(small[2]):
        assert col[pairs[inj[j]]]==tuple(x+(0,) for x in small[3][p])
    assert b=={inj[j]:c for j,c in w.items()}
    for j in inj:
        i,k=pairs[j]
        for x in col[i,k]:
            for a in [names[i],names[k]]:
                t=pts[a][x]
                assert sum(cup(t,l)==1 and cup(a,l)==1 for l in avoid)==1
    print(7,4,len(names),len(pairs),len(rows),len(T),"theta",rank,"removed",len(trans),
          "last",B["rows"],B["columns"],"gap",len(g)-v["replay"]["rank"],flush=True)
    doc=dict(theta=u,last=v,original=matrix(rows,rho),indices=f,trans=trans,remaining=g,
             first=steps,first_indices=indices,original_theta=matrix(range(len(pairs)),T),
             recovery=sorted(b.items()),inclusion=inj)
    blob=json.dumps(doc,sort_keys=True,separators=(",",":")).encode()
    if review:
        assert blob==path.read_bytes()
    else:
        path.write_bytes(blob)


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
    for n in (4,5,6):
        run(n,args.out,args.replay)
    seven(args.out,args.replay)
    print("complete","review" if args.replay else "solve")
