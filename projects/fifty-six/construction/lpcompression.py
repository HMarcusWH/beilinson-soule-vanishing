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
from loop import *
from relators import recover,find_moves
from files import read
from stress import adversarial
C=read('pentads.csv')
G,F=adversarial(C)
R,T,n,k=recover(G,F)
D=fox(G,R);q,res=support_rule(D,T)
W=boundary(T)
def compress(G,F,R,T,D):
    # Every active source/target pair can choose a chart already in G.
    hard=[i for i,row in enumerate(D) if len(row)>2]
    J={j for i in hard for j,g in D[i]}
    assert all(all((j in J)==(i in hard) for j,g in row) for i,row in enumerate(D))
    # Enumerate admissible 4-point chart changes with the actual sign.
    # No precomputed list of generators and no given 6-point chain.
    trans=defaultdict(set)
    for i in hard:
        (t,m),=F[i].items()
        im=move(G[i],F[i])
        (v,n),=im.items()
        for perm in permutations(range(4)):
            if sign(perm)*m!=n:continue
            u=tuple(v[a] for a in perm)
            if cr(t)!=cr(u):continue
            g=transport(t,u)
            trans[min(g,inv(g))].add(i)
    choices={}
    pivots=[]
    for h in sorted(trans,key=lambda h:(-len(trans[h]),h)):
        active=trans[h].difference(choices)
        if not active:continue
        pos=next((i for i in sorted(active) if G[i] in (h,inv(h))),None)
        if pos is None:continue
        pivots.append(pos)
        for i in active:
            g=G[pos]
            if move(g,F[i])==move(G[i],F[i]):choices[i]=(pos,1)
            else:
                assert move(inv(g),F[i])==move(G[i],F[i])
                choices[i]=(pos,-1)
    assert len(choices)==len(hard)
    print('active',len(hard),'columns',len(J),'pivots',pivots,sorted(Counter(p for p,r in choices.values()).values()))
    R1=[];B=[];hF=[{} for i in G]
    for i in hard:
        p,o=choices[i]
        g=G[p]
        df=F[i] if o>0 else lin((-1,move(G[i],F[i])))
        hF[p]=lin((1,hF[p]),(1,df))
        if p==i:continue
        w=(i+1,-o*(p+1))
        a=mul(inv(g) if o>0 else g,G[i])
        assert move(a,F[i])==F[i] and mul(a,a)==unit
        n=1 if a==unit else 2
        R1.append(w*n);B.append(lin((Q(1,n),F[i])))
    print('change',len(R1),'word lengths',Counter(map(len,R1)))
    oldhard=[f if i in hard else {} for i,f in enumerate(F)]
    assert operator(fox(G,R1),B)==vdiff(oldhard,hF)
    assert delta(G,hF)==delta(G,F)
    # Recover only the compressed component.
    R2,T2,arcs,cycles=recover(G,hF)
    D2=fox(G,R2)
    assert operator(D2,T2)==boundary(hF)
    q2,err2=support_rule(D2,T2)
    assert not any(err2)
    print('compressed',arcs,cycles,len(R2),'new row lengths',Counter(map(len,D2)),'added words',R2)
    # Retain ALL old coefficients T. Add only zero coefficients on new words.
    q0,err=support_rule(D,T)
    qold=[t if j in J else a for j,(a,t) in enumerate(zip(q0,T))]
    extra=boundary(B)+vdiff(T2,q2)
    R3=R+R1+R2
    T3=T+[{} for a in extra]
    Q3=qold+[lin((-1,a)) for a in extra]
    D3=fox(G,R3)
    assert [{(j,g):m for (j,g),m in row.items() if j<len(R)} for row in D3]==D
    assert boundary(Q3)==boundary(T3)
    assert not any(operator(D3,Q3))
    print('final',len(G),len(R3),sum(map(len,Q3)),Counter(map(len,D3)),'defect',sum(map(len,operator(D3,Q3))))
    return R3,T3,Q3,D3,hF
R3,T3,Q3,D3,hF=compress(G,F,R,T,D)
L,B=assemble(C,G,F,D3,T3,Q3,Q(2179),Q(3943))
print(len(L),sum(map(len,B)),len(project(L)))
assert project(d(L))==project(C)
assert len(G)==480 and len(R)==422 and len(R3)==515
assert sum(map(len,res))==384 and len(L)==3024 and sum(map(len,B))==2624
write_cert('stress',C,G,F,R3,T3,Q3,L,B,dict(previous=len(R)))
