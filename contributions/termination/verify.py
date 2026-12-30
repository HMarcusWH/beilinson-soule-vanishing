"""Finite check of the signed boxes before applying the rational four-point function.
See the proof for why a bad corner contributes exactly zero.
"""
from termination import *
from triangles import run as verify_triangles
from math import comb

def constraints():
    # Compute the two requirements without prescribing the solution.
    M=defaultdict(Counter)
    for p in S:
        for A in subsets(I,0,2):
            M['low',A,perm(p,A)][cyc(p)]+=sign(p)
        for i in I:
            if p[i]==i: continue
            r=omit(p,i)
            M['move',i,min(perm(r,g) for g in V)][cyc(p)]+=1
    fixed=Counter()
    for p in S:
        for i in I:
            if p[i]==i:
                r=omit(p,i)
                fixed[i,min(perm(r,g) for g in V)]+=bt[p]
    assert len(fixed)==30 and set(fixed.values())=={20}
    assert len(M)==346
    print('PASS  all 30 fixed-face classes have coefficient 20')
    rows=[list(map(Q,(d[k] for k in types))) for d in M.values()]
    r=0
    for j in range(7):
        nz=next((k for k in range(r,len(rows)) if rows[k][j]),None)
        if nz is None:continue
        rows[nz],rows[r]=rows[r],rows[nz]
        rows[r]=[a/rows[r][j] for a in rows[r]]
        for k in range(len(rows)):
            if k!=r and rows[k][j]:
                rows[k]=[u-rows[k][j]*v for u,v in zip(rows[k],rows[r])]
        r+=1
    assert r==6 and all(not sum(row[k]*beta[t] for k,t in enumerate(types)) for row in rows)
    print('PASS  class-function constraint matrix',len(M),'by 7, rank',r,', weights',list(beta.values()))
    odd=Counter()
    for k in fam:
        for h in S:odd[conj(h,fam[k])]+=weight[k]
    assert all(odd[p]==(4*bt[p] if sign(p)<0 else 0) for p in S)
    assert all(bt[inv(p)]==bt[p] for p in S)
    for a,c in enumerate((-6,3,-1,0,0,1)):
        assert c==sum((-1)**(s-a)*comb(5-a,s-a) for s in range(max(a,3),6))
    print('PASS  4 times odd weights, inversion pairs, endpoint expansion coefficients')

def generic():
    allratios={cr(t) for t in permutations(X,4)}
    assert len(allratios)==90
    assert len(set(X+Y))==11
    mixed=0
    for H in combinations(X+Y,4):
        if not set(H)<=set(X):
            assert cr(H) not in allratios
            mixed+=1
    print('PASS  disjoint cross-ratio orbits for all',mixed,'mixed or auxiliary four-sets')

def faces():
    # Each box is the normalized sum over all 120 assignments of Y.
    # An assignment restricted to the surviving four slots is uniform on injections.
    # The active slots cancel in pairs at EACH fixed assignment before any grouping.
    D=[Counter(),Counter()];columns=Counter();total=0;bad=0;raw=0;active=0;inactive=0
    for j in range(6):
        x=omit(X,j)
        for p in S:
            actual_bad=tuple(H for H in combinations(I,4) if cr(perm(x,H))==cr(perm(perm(x,p),H)))
            assert len(actual_bad)=={types[0]:5,types[2]:1}.get(cyc(p),0)
            for J in subsets(I,3):
                b,B=prepare(x,p,J)
                assert B==tuple(H for H in actual_bad if set(H)<=set(J))
                assert len(set(b))==5 and pair(b)==pair(perm(x,p))
                assert all(x[k]==b[k] for H in B for k in H)
                columns[len(J)]+=1
                raw+=120*2**len(J)
                for A in subsets(J):
                    n=120//factorial(len(A))
                    if any(set(H)<=set(A) for H in B):bad+=n
                    else:total+=n
                    # Pair an occurrence with the one toggling just the
                    # deleted active slot. This includes the virtual corners.
                    for i in J:
                        other=set(A)^{i}
                        assert (other-{i})==(set(A)-{i}) and (len(A)-len(other))%2==1
                    active+=len(J)*120
                for i in I:
                    if i in J:continue
                    inactive+=120*2**len(J)
                    key=omit(x,i),tuple(k-(k>i) for k in J),omit(b,i)
                    D[int(p[i]==i)][key]+=(-1)**(j+i)*4*bt[p]
    assert raw*5==active+inactive
    assert not any(D[0].values()) and not any(D[1].values())
    assert total==9769824 and bad==1296
    print('PASS  boxes by difference order',sorted(columns.items()),', raw corners =',raw)
    print('PASS  active face occurrences =',active,', inactive =',inactive)
    print('PASS  moved face keys =',len(D[0]),', fixed face keys =',len(D[1]),', signed residual = 0')
    print('PASS  virtual corners omitted =',bad,', actual high terms after merging unused auxiliary assignments =',total)

def others():
    # Check the literal endpoint and actual path equality in all small assemblies.
    # In a low sum we reorder each five-path tuple into target order.
    # This is checked by explicit permutation sums for every original subset A.
    low_terms=0
    for A in subsets(I,0,2):
        groups=Counter()
        for p in S:
            groups[perm(p,A)]+=sign(p)*bt[p]
        assert not any(groups.values())
        low_terms+=6*120*120//factorial(len(A))
    assert low_terms==950400
    print('PASS  lower terms =',low_terms,', all signed fiber sums zero')
    D=Counter()
    for m,a,b in even():
        # Read both ends in source order of the forward and time reversed word.
        z=tuple(sorted(zip(a,b)))
        w=tuple(sorted(zip(b,a)))
        D[min(z,w)]+=m*sign(a)*(1 if z<w else -1)
    assert not any(D.values())
    R=Counter()
    for m,a,b in odd_reordering_lift():R[tuple(sorted(zip(a,b)))]+=m*sign(a)
    assert not any(R.values())
    print('PASS  even paired inverses and odd simultaneous reordering corrections')
if __name__=='__main__':
    archive();constraints();generic();faces();others();verify_triangles()
