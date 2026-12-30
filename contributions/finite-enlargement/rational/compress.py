"""Express all extra relations with one fixed list of square columns."""
from actual import *
def word(a):
    if a<neg(a):return spelling(a)
    return tuple(-i for i in reversed(spelling(neg(a))))
def exchange(a,b):
    # chronological: g_b g_a = g_y g_x
    x=neg(across(a,neg(b)));y=across(neg(b),a)
    assert nf((b,a))==nf((y,x))
    return x,y
def orbit(w):
    for sign,u in [(1,w),(-1,inverse(w))]:
        for j in range(4):yield u[j:]+u[:j],sign,nf(inverse(u[:j][::-1]))
def squares():
    reps=set()
    for i,j in combinations(range(1,6),2):
        for a,b in product(L[i],L[j]):
            u,v=exchange(a,b)
            r=a,b,neg(v),neg(u)
            reps.add(min(w for w,s,t in orbit(r)))
    assert 4*len(reps)==sum(len(L[i])*len(L[j])for i,j in combinations(range(1,6),2))
    loc={};rels=[]
    for j,w in enumerate(sorted(reps)):
        for t,s,g in orbit(w):
            assert t not in loc
            loc[t]=(j,s,g)
        rels.append(tuple(i for a in w for i in word(a)))
    return rels,loc
def reduce(w,loc):
    w=[slot(i) for i in w];p=0
    while p+1<len(w):
        a,b=w[p:p+2]
        if a==neg(b):del w[p:p+2]
        elif norm(a)>norm(b):
            x,y=exchange(a,b)
            j,s,g=loc[a,b,neg(y),neg(x)]
            yield j,s,nf(g+tuple(reversed(w[:p])))
            w[p:p+2]=[x,y]
        else:p+=1;continue
        p=max(p-1,0)
    assert not w
def main():
    d=json.loads(Path('fox.json').read_text())
    points=[tuple(w)for w in d['points']]
    def unpack(v):return {tuple(points[i]for i in a):m for m,*a in v}
    C=unpack(d['C']);F=list(map(unpack,d['F']));T=list(map(unpack,d['T']))
    R=d['R'];A=d['A'];Q=list(map(unpack,d['Q']))
    B,loc=squares()
    new=[Counter()for _ in B]
    for w,v in zip(A,Q[len(R):]):
        for j,s,g in reduce(w,loc):addmove(new[j],g,v,s)
    X=list(map(sparse,new))
    assert not any(map(bd,X))
    assert action(A,Q[len(R):],len(allslots))==action(B,X,len(allslots))
    print('square list',len(B),'before dropping free reductions')
    def cancel(w):
        t=[]
        for i in w:
            if t and t[-1]==-i:t.pop()
            else:t.append(i)
        return tuple(t)
    BX=[(cancel(b),x) for b,x in zip(B,X) if cancel(b)]
    B,X=map(list,zip(*BX))
    print('nonempty square columns',len(B),'used',sum(bool(x)for x in X))
    data=encode(C,F,R,T,B,Q[:len(R)]+X)
    text=json.dumps(data,sort_keys=True,separators=(',',':'))
    path=Path('square.json')
    if path.exists():assert text==path.read_text()
    else:path.write_text(text)
    check(json.loads(text))
if __name__=='__main__':main()
