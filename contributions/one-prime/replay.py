"""Generate and verify finite-support primitives on noncompact quotients."""
from cusp import Cubes, sp, math
from pathlib import Path
import json,sys
if not __debug__:raise RuntimeError('Assertions required')
def clear(A):
    d=math.lcm(*(int(x.q)for x in A))
    B=A*d
    assert all(x.is_Integer for x in B)
    return d,B
def matrix(A):
    return [[int(x)for x in row]for row in A.tolist()]
def verify(q):
    X=Cubes(q);Y=Cubes(q,(0,1,2,3,4),5)
    M=X.mat();U=sp.Matrix.hstack(*M.nullspace())
    d,U=clear(U)
    V=sp.Matrix.hstack(*(X.T(v)for v in U.columnspace()))
    r=U.cols; idx=list(U.T.rref()[1])
    T=U[idx,:].inv()*V[idx,:]
    assert U*T==V and M*V==sp.zeros(M.rows,r)
    L=(q+1)*sp.eye(r)-T
    denom,P=clear(U*L.inv())
    assert M*P==sp.zeros(M.rows,r)
    assert (q+1)*P-sp.Matrix.hstack(*(X.T(v) for v in [P[:,j] for j in range(r)]))==denom*U
    # Integer vector valued functions for all r input columns simultaneously.
    zero=(0,)*r;old=list(map(tuple,matrix(P)));target=list(map(tuple,matrix(denom*U)))
    def read(g,n,t):return g[X.get(n,t)]if n<4 else zero
    def sub(a,b):return tuple(x-y for x,y in zip(a,b))
    def add(a,b):return tuple(x+y for x,y in zip(a,b))
    def potential(n,t):
        b,u=Y.flip((n,t),4)
        return sub(read(old,b,u[:4]),read(old,n,t[:4]))
    H=[potential(n,t)for n,t in Y.cells]
    def new(n,t):return H[Y.get(n,t)]if n<5 else zero
    nflip=nface=active=0;last=0; max_n=0
    for j,(n,t) in enumerate(Y.cells):
        assert Y.canonical(n,t)==t
        if n>=4:assert H[j]==zero
        if H[j]!=zero:
            active+=1; max_n=max(max_n,n)
        for i in range(5):
            s=Y.flip((n,t),i);u=Y.flip(s,i)
            assert u[0]==n and Y.canonical(*u)==t
            assert add(H[j],new(*s))==zero
            if s[0]>=5:last+=1
            nflip+=1
            if t[i]!=q:continue
            val=zero
            for y in Y.r:
                b=t[:i]+(y,)+t[i+1:]
                z=new(n,b)
                if i==4:assert z==potential(n,b)
                val=add(val,z)
            expected=read(target,n,t[:4])if i==4 else zero
            assert val==tuple(-x for x in expected)
            nface+=1
    assert last>0
    # Remove an entire signed five-cell orbit, not just one marking.
    j=next(j for j,h in enumerate(H) if h[0])
    todo=[j];seen=set()
    while todo:
        a=todo.pop()
        if a in seen:continue
        seen.add(a)
        for i in range(5):todo.append(Y.get(*Y.flip(Y.cells[a],i)))
    assert all(H[a][0] for a in seen)
    err=[0]*5
    for n,t in Y.cells:
        for i in range(5):
            if t[i]!=q:continue
            ids=[Y.get(n,t[:i]+(x,)+t[i+1:]) for x in Y.r]
            err[i]+=bool(sum(H[a][0]for a in ids if a in seen))
    assert all(err)
    print('q',q,'old rows',M.rows,'nullity',r,'det',L.det(),'common denominator',denom,
          'active',active,'height',max_n,'flips',nflip,'faces',nface,'outside flips',last,'deleted-orbit errors',err,flush=True)
    tden,tmat=clear(T)
    return dict(q=q,old_cells=X.cells,new_cells=Y.cells,basis=matrix(U),
        T_numerator=matrix(tmat),T_denominator=tden,det=int(L.det()),denominator=denom,old_preimage=matrix(P),
        primitive=H,control_deleted=sorted(seen),control_errors=err)
if __name__=='__main__':
    base=Path(__file__).resolve().parent
    for q in (5,7,11,13,17,19,23,29,31):
        a=verify(q)
        s=json.dumps(a,sort_keys=True,separators=(',',':'))
        p=base/('q%d.json'%q)
        if '--create' in sys.argv and not p.exists():p.write_text(s)
        assert s==p.read_text()
    print('PASS all nine noncompact examples')
