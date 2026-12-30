"""Finite local certificate covering every nonidentity choice for every face pair."""
from loop import *
from relators import recover_flow,find_moves
from files import read
C=read('pentads.csv')
H,c=find_moves(C)
assert len(H)==4
inc=defaultdict(list)
for t,m in C.items():
    for k in range(5):
        u=omit(t,k)
        inc[project_key(u)[0]].append((u,m*(-1)**k))
A=[];B=[];Y=[{}for _ in H]
counts=Counter()
for (u,m),(v,n) in inc.values():
    f={u:-m};z={v:n}
    maps={transport(u,p)for p in permutations(v)if cr(u)==cr(p) and chain([(-m,p)])==z}
    assert len(maps)==4 and all(move(g,f)==z for g in maps)
    maps.discard(unit)
    if f==z:
        counts['same',len(maps)]+=1
        assert all(mul(g,g)==unit for g in maps)
        continue
    counts['moved',len(maps)]+=1
    match=[(j,h) for j,g in enumerate(H)for h in (g,inv(g))if h in maps]
    (j,h),=match
    if j in B:assert A[B.index(j)]==h
    else:A.append(h);B.append(j)
    Y[j]=lin((1,Y[j]),(1,d(f)))
    for g in maps:
        K=mul(inv(h),g)
        assert mul(K,K)==unit and move(K,f)==f
        # The two-letter switch repeated once or twice has this exact output.
        a=1+(K!=unit)
        assert operator(fox([g,h],[(1,-2)*a]),[lin((Q(1,a),d(f)))])==[d(f),lin((-1,d(f)))]
assert counts=={('same',3):384,('moved',4):96}
roots=[A[B.index(j)]for j in range(len(H))]
assert not delta(roots,Y)
w,T,_,_=recover_flow(roots,Y)
assert len(w)==1 and len(w[0])==8 and not any(boundary(T))
assert operator(fox(roots,w),T)==Y
print('PASS local choices',dict(counts),'core word',w[0],'closed terms',len(T[0]))
print('All 3^384 * 4^96 labelled gluings covered by the same four auxiliary maps and at most 481 extra words')
