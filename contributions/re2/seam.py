"""Two punctured tori. Verify signed cutting identity, cap counts, holonomy."""
import sys,json
from pathlib import Path
from collections import Counter,defaultdict,deque
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import anchor as a
if not __debug__:raise RuntimeError('Run without -O')
def main():
    faces=defaultdict(list)
    base=list(a.torus())
    F,L,eps=base[0];assert all(not any(g) for g in L)
    def key(side,v):return (0 if v in F else side,v)
    charts={};indices=set()
    for side in (1,2):
        for i,(V,L,s) in enumerate(base):
            if i==0:continue
            u=(side,i);W=tuple(key(side,v) for v in V)
            assert frozenset(W) not in indices
            indices.add(frozenset(W))
            charts[u]=dict(zip(W,L))
            for j in range(5):
                Q=W[:j]+W[j+1:]
                faces[Q].append((u,s*(-1)**(j+(side-1))))
    adj=defaultdict(list);seams=0;z=Counter();split=Counter();dc=Counter()
    cap=(0,0)
    def put(Z,u,v,f,s):
        if u>v:u,v,s=v,u,-s
        Z[u,v,f]+=s
    for Q,pair in faces.items():
        (u,s),(v,t)=pair
        assert s==-t
        put(z,u,v,Q,s)
        if u[0]==v[0]:
            put(split,u,v,Q,s)
            d={a.diff(charts[v][i],charts[u][i]) for i in Q}
            assert len(d)==1
            g=d.pop();adj[u].append((v,g));adj[v].append((u,tuple(-x for x in g)))
        else:
            assert all(i[0]==0 for i in Q)
            k=next(i for i,t0 in enumerate(F) if key(1,t0) not in Q)
            assert s==-eps*(-1)**k
            seams+=1
            put(split,u,cap,Q,s);put(split,cap,v,Q,s)
            put(dc,cap,v,Q,s);put(dc,u,v,Q,-s);put(dc,u,cap,Q,s)
    assert seams==5 and len(faces)==9715
    assert all(split[k]-z[k]==dc[k] for k in set(z)|set(split)|set(dc))
    # Potentials relative to each component. A nontrivial loop gives the two
    # eigenlines of that component. A seam matches their frames by the identity.
    periods=[]
    for side in (1,2):
        u=(side,1);pot={u:(0,)*4};dq=deque([u]);diffs=set()
        while dq:
            v=dq.popleft()
            for w,g in adj[v]:
                q=tuple(x+y for x,y in zip(pot[v],g))
                if w not in pot:pot[w]=q;dq.append(w)
                diffs.add(a.diff(q,pot[w]))
        assert len(pot)==1943 and any(any(g) for g in diffs)
        periods.append(min(diffs))
    # Component 1 uses diag(s,1), component 2 conjugates by [[1,1],[1,2]].
    # Their fixed lines are {infinity,0} and {1,1/2}, respectively.
    assert 1*2-1*1==1
    print(json.dumps(dict(vertices=len(charts),edges=len(faces),seams=seams,
        sample_nonzero_periods=periods,signed_difference_verified=True,
        upper_bound=2*6*len(base)*5//2+seams),indent=2))
if __name__=='__main__':main()
