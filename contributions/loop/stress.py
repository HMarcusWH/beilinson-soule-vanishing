from loop import *
from relators import *
from gluing import X
def adversarial(C,offset=0):
    incid=defaultdict(list)
    for t,m in C.items():
        for i in range(len(t)):
            u=omit(t,i)
            incid[project_key(u)[0]].append((u,m*(-1)**i))
    G=[];F=[]
    for j,r in enumerate(incid.values()):
        assert len(r)==2
        (u,m),(v,n)=r
        gs=[]
        for p in permutations(range(4)):
            if m!=-n*sign(p):continue
            w=tuple(v[i] for i in p)
            if cr(w)!=cr(u):continue
            g=transport(u,w)
            if g!=unit:gs.append(g)
        g=gs[(j+offset)%len(gs)]
        G.append(g);F.append({u:-m})
    assert delta(G,F)==d(C)
    return G,F
