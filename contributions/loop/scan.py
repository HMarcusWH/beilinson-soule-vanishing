from loop import *
from collections import defaultdict,deque
def glue(C,G):
    rows=defaultdict(list)
    for i,(t,n) in enumerate(C.items()):
        for j in range(len(t)):
            u=omit(t,j)
            rows[project_key(u)[0]].append((i,n*(-1)**j,u))
    edges=[];adj=defaultdict(list);counts=Counter()
    for r in rows.values():
        assert len(r)==2
        (i,m,U),(j,n,V)=r
        opts=[]
        for a,g in [(0,unit)]+[(s*(k+1),H) for k,h in enumerate(G) for s,H in [(1,h),(-1,inv(h))]]:
            k,t=norm(apply(g,U))
            if t==V and n==-m*k:opts.append((a,g))
        if not opts:print(U,V);raise ValueError('none')
        a,g=opts[0]
        counts[len(opts)]+=1
        edges.append((i,j,a,g,m,U))
        adj[i].append((j,g));adj[j].append((i,inv(g)))
    done=set();parts=[]
    for r in range(len(C)):
        if r in done:continue
        L=deque([r]);seen={r:unit};H=set()
        while L:
            v=L.popleft();done.add(v)
            for w,g in adj[v]:
                if w not in seen:seen[w]=mul(seen[v],inv(g));L.append(w)
                else:H.add(mul(seen[w],mul(g,inv(seen[v]))))
        parts.append((len(seen),len(H-{unit}),orbit(H),H))
    F=[{} for _ in G]
    for i,j,a,g,m,U in edges:
        if a==0:continue
        k=abs(a)-1
        V={U:-m} if a>0 else move(g,{U:m})
        F[k]=lin((1,F[k]),(1,V))
    assert d(C)==delta(G,F)
    return F,parts,Counter(abs(a) for i,j,a,g,m,U in edges),counts
