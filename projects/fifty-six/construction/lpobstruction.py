from pathlib import Path
import json
def write_cert(name,C,G,F,R,T,q,L,B,extra):
    def vec(t):return [None if x is None else str(x) for x in t]
    def dump(v):return [[str(m),*vec(t)] for t,m in v.items()]
    state=dict(C=dump(C),G=list(map(vec,G)),F=list(map(dump,F)),R=R,T=list(map(dump,T)),Q=list(map(dump,q)),L=dump(L),B=list(map(dump,B)),**extra)
    a=Path('data')/(name+'.json')
    a.parent.mkdir(exist_ok=True)
    b=json.dumps(state,sort_keys=True,separators=(',',':')).encode('ascii')
    if a.exists():
        assert b==a.read_bytes(),name
    else:a.write_bytes(b)
    print(name,len(b),'bytes')
def trivalent(G,F,R,T):
    # Applied to a matrix with four distinct occurrences in each row.
    D=fox(G,R);n=len(G)
    assert len(set(G))==n and all(len(row)==4 for row in D)
    pools=[set(list(row)[2:]) for row in D]
    ext=G.copy()
    for i,g in enumerate(G):
        h=mat(1,151+100*i,0,1)
        ext.extend([mul(h,g),h])
    assert len(set(ext+[unit]))==len(ext)+1
    R1=[];T1=T.copy()
    for j,w in enumerate(R):
        v=[];y=unit
        for signid in w:
            i=abs(signid)-1
            g=G[i]
            z=mul(g if signid>0 else inv(g),y)
            if (j,y if signid>0 else z) in pools[i]:
                b=n+2*i+1
                v.extend([b,-b-1] if signid>0 else [b+1,-b])
            else:v.append(signid)
            y=z
        R1.append(tuple(v))
    for i,row in enumerate(D):
        b=n+2*i+1
        R1.append((b,-b-1,-i-1))
        T1.append(lin(*[(-row[j,g],move(g,T[j])) for j,g in pools[i]]))
    F1=F+[{} for _ in range(2*n)]
    D1=fox(ext,R1)
    assert all(len(row)==3 for row in D1)
    assert operator(D1,T1)==boundary(F1)
    ell=[1]+[0]*(n-1)+[1,0]+[0]*(2*n-2)
    assert all(sum(a*m for a,row in zip(ell,D1) for (k,g),m in row.items() if k==j)==0 for j in range(len(T1)))
    print('trivalent',len(ext),len(R1),'rows',Counter(map(len,D1)),'arcs',sum(map(len,R1)))
    return ext,F1,R1,T1,ell
from loop import *

def coords(x):
    return lambda ids:tuple(x[i] for i in ids)
def val(x,p):
    assert x
    def v(n):
        k=0
        while n%p==0:n//=p;k+=1
        return k
    return v(x.numerator)-v(x.denominator)
def omega(t):
    x=cr(t);y=1-x
    return val(x,2)*val(y,3)-val(x,3)*val(y,2)

def test():
    X=(None,*map(Q,[0,1,3,17,59]))
    assert generic(X)
    at=coords(X)
    A=[[0,1,2,3],[0,1,3,4],[0,1,4,2],[2,3,1,4],[2,3,4,0]]
    G=[transport(at([a,b,c,d]),at([b,a,d,c])) for a,b,c,d in A]
    assert len(set(G))==5 and all(mul(g,g)==unit!=g for g in G)
    F=[chain([((-1)**i,at(t))]) for i,t in enumerate(A)]
    C=d(single(*X))
    assert delta(G,F)==d(C)=={} and all(move(g,f)==f for g,f in zip(G,F))
    assert len(project(C))==6
    R=[(1,2,3,-1,-2,-3),(1,4,5,-1,-4,-5)]+[(j,j) for j in range(2,6)]
    T=[chain([(-1,at(t))]) for t in [[0,1,2],[2,3,0]]]
    for i,(a,b,c,d0) in enumerate(A[1:]):
        T.append(chain([((-1)**i,at([a,c,d0]))]))
    D=fox(G,R)
    assert operator(D,T)==boundary(F)
    assert all(len(r)==4 for r in D)
    print('rows',list(map(len,D)),'words',list(map(len,R)))
    # These words arise on simple directed circuits in the actual ordered flow.
    arcs=Counter()
    for i,f in enumerate(F,1):
        for t,m in d(f).items():
            for perm in permutations(range(3)):
                u=tuple(t[j] for j in perm)
                if sign(perm)*m<0:arcs[apply(G[i-1],u),-i]+=1
                else:arcs[u,i]+=1
    walks=Counter()
    for t,r in zip(T,R):
        (u,m),=t.items()
        for perm in permutations(range(3)):
            start=tuple(u[j] for j in perm)
            w=r if sign(perm)*m>0 else tuple(-j for j in reversed(r))
            v=start;seen=set()
            for a in w:
                assert v not in seen;seen.add(v)
                walks[v,a]+=1;v=apply(G[abs(a)-1],v)
            assert v==start
    assert arcs==walks
    print('arcs',len(arcs),sum(arcs.values()),'circuits',len(R)*6)
    b=[[sum(n for (k,g),n in row.items() if k==j) for j in range(len(R))] for row in D]
    o=[sum(m*omega(t) for t,m in f.items()) for f in F]
    print('augmentation',b,'wedge',o)
    assert o[0] and not any(b[0])
    for p in permutations(range(4)):assert omega(at(p))==sign(p)*omega(at(range(4)))
    for t in C:assert not sum(m*omega(z) for z,m in d(single(*t)).items())
    q,res=support_rule(D,T)
    assert any(res)
    Rp=R+[(1,1)]
    Dp=fox(G,Rp)
    Tp=T+[{}]
    V=[{},{}]+[lin((Q(1,2),d(f))) for f in F[1:]+F[:1]]
    assert operator(Dp,V)==boundary(F)
    assert not any(boundary(V))
    qp=vdiff(Tp,V)
    assert not any(operator(Dp,qp)) and boundary(qp)==boundary(Tp)
    L,B=assemble(C,G,F,Dp,Tp,qp,Q(2179),Q(3943))
    assert project(d(L))==project(C)
    print('old residual',sum(map(len,res)),'one repair column',Rp[-1],'final',sum(map(len,operator(Dp,qp))))
    write_cert('obstruction',C,G,F,Rp,Tp,qp,L,B,dict(previous=len(R)))
    ext,f,r,t,ell=trivalent(G,F,R,T)
    rr=r+[(1,1)]
    D3=fox(ext,rr)
    tt=t+[{}]
    vv=V[:len(T)]+[{} for _ in G]+[V[-1]]
    # The previously closed coefficients lift to the bridge columns too.
    part=operator(D3,vv)
    for i,g in enumerate(G):
        vv[len(T)+i]=lin((-1,part[len(G)+2*i]))
    assert operator(D3,vv)==boundary(f)
    qq=vdiff(tt,vv)
    l,b0=assemble(C,ext,f,D3,tt,qq,Q(2179),Q(3943))
    write_cert('trivalent',C,ext,f,rr,tt,qq,l,b0,dict(previous=len(r),ell=ell))
if __name__=="__main__":test()
