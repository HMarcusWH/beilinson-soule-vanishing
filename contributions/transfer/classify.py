"""Enumerate actual lattice patterns of concurrent exceptional classes with no disjoint pair.
No geometric realizability assumption or inference. Python 3.10+ standard library.
"""
from replay import *
def dot(x,y):
    return x[0]*y[0]-sum(a*b for a,b in zip(x[1:],y[1:]))
def orbits(n):
    H,*E=[tuple(int(i==j) for j in range(n+1)) for i in range(n+1)]
    roots=[sub(a,b) for a,b in zip(E,E[1:])]+[sub(sub(sub(H,E[0]),E[1]),E[2])]
    def reflect(x,a): return tuple(y+z*dot(x,a) for y,z in zip(x,a))
    def orbit(x,gens):
        found={x}; q=[x]
        while q:
            w=q.pop()
            for f in gens:
                v=f(w)
                if v not in found: found.add(v);q.append(v)
        return found
    lines=orbit(E[0],[lambda x,a=a:reflect(x,a) for a in roots])
    assert len(lines)=={4:10,5:16,6:27,7:56}[n]
    perms=[{x:reflect(x,a) for x in lines} for a in roots]
    def enum(prev,tail):
        yield prev
        for i,v in enumerate(tail):
            yield from enum(prev+(v,),[x for x in tail[i+1:] if dot(x,v)>0])
    allsets=set(map(frozenset,enum((),sorted(lines))))
    total=len(allsets); records=[]
    for r in range(n//2+1+(n==7)):
        marks=[sub(sub(H,E[2*i]),E[2*i+1]) for i in range(min(r,3))]
        ac=add(H,add(H,H))
        for e in E: ac=sub(ac,e)
        if r==4: marks.append(sub(ac,E[-1]))
        for partner in ([False,True] if n==7 and r==2 else [False]):
            if partner: marks[1]=sub(ac,marks[0])
            group=orbit(frozenset(marks),[lambda v,p=p:frozenset(p[w] for w in v) for p in perms])
            assert group <= allsets
            allsets-=group
            print('n',n,'r',r,'pair',partner,'size',len(group),flush=True)
            data=planes(n,r,partner)
            data.update(n=n,r=r,partner=partner,patterns=len(group),
                        pair_intersections=sorted(dot(a,b) for a,b in combinations(marks,2)))
            records.append(data)
    assert not allsets, (len(allsets),next(iter(allsets)))
    assert sum(a['patterns'] for a in records)==total
    return records
if __name__=='__main__':
    out=[]
    for n in range(4,8):
        out.extend(orbits(n))
    with open('orbits.json','w') as f:json.dump(out,f,indent=2)
