"""Look for a finite obstruction to the affine lift dictionary via one-use rows.
Each term can split among *all* columns in the same signed endpoint-symbol class.
This relaxation includes endpoint-preserving reorderings and global inversion.
"""
import csv
from collections import Counter, defaultdict
from residual import rows, inverse, endpoint, Q, put

def group_key(R):
    S=Counter()
    for t in R:
        w=endpoint(t); put(S,w,1/w,1)
    c=1 if S[min(S)]>0 else -1
    return tuple((w,c*n) for w,n in sorted(S.items()) if n),c

def main():
    bykey=defaultdict(list); need=Counter(); cols=[]; src=[]
    with open('paired-endpoints.csv') as f:
        for i,(piece,h,fam,coeff,u,v,w,z) in enumerate(list(csv.reader(f))[1:]):
            R=rows((Q(u),Q(v)),(Q(w),Q(z)))
            key,sg=group_key(R)
            need[key]+=sg*int(coeff)
            D=Counter()
            for a in R: put(D,a,inverse(a),sg)
            D={a:n for a,n in D.items() if n}
            bykey[key].append(i);cols.append(D);src.append((piece,h,fam))
    print("nonzero endpoint classes =",sum(bool(x) for x in need.values()),"out of",len(bykey))
    print("column sizes by endpoint class =",sorted(Counter(map(len,bykey.values())).items()))
    print("distinct oriented affine columns =",len({tuple(sorted(x.items())) for x in cols}))
    print("absolute class totals =",sorted(Counter(map(abs,need.values())).items()))
    reps={};ind=[];original=bykey;bykey=defaultdict(set)
    for K,indices in original.items():
        for i in indices:
            rep=reps.setdefault(tuple(sorted(cols[i].items())),i)
            bykey[K].add(rep)
    ind=sorted(reps.values())
    assert sum(map(len,bykey.values()))==len(ind)
    print("distinct choices per class =",sorted(Counter(map(len,bykey.values())).items()))
    incidence=defaultdict(set)
    for i in ind:
        for a in cols[i]: incidence[a].add(i)
    print("rational-function rows per multiplicity =",sorted(Counter(map(len,incidence.values())).items()))
    live=set(ind); pivots={}
    while True:
        singles={next(iter(v)):t for t,v in incidence.items() if len(v)==1}
        if not singles: break
        for i,a in sorted(singles.items()):
            pivots[i]=a;live.remove(i)
            for t in cols[i]: incidence[t].remove(i)
    print("columns forced to zero by singleton rows =",len(pivots),"remaining =",len(live))
    failed=[k for k,L in bykey.items() if need[k] and not any(i in live for i in L)]
    print("endpoint classes contradicted =",len(failed))
    K=next(iter(failed),None)
    if K:
        print("first obstruction, required coefficient =",need[K],"eliminated row indices (zero-based) =",sorted(bykey[K]))
    # Recheck the triangular pivot witness, including dependencies on earlier rows.
    active=defaultdict(set)
    for i in ind:
        for a in cols[i]: active[a].add(i)
    with open('affine-pivots.csv','w',newline='') as f:
        w=csv.writer(f);w.writerow(['row_index','deleted','word','family','pivot_sign_bit','pivot_factors','value','required_class_total'])
        for i,a in pivots.items():
            assert active[a]=={i} and cols[i][a]
            for t in cols[i]:active[t].remove(i)
            key,sg=group_key(cols_as_signed_word(cols[i]))
            assert sg==1
            w.writerow([i,*src[i],a[0],' '.join(f'{c}^{n}' for c,n in a[1]),cols[i][a],need[key]])
    # Try signed mixing of the same families, one arbitrary coefficient per oriented column.
    assert failed, "singleton method inconclusive"
    print("PASS  no exact cancellation preserving these endpoint class totals in this affine dictionary")

def cols_as_signed_word(D):
    return [t if x>0 else inverse(t) for t,x in D.items() for _ in range(abs(x))]

if __name__=='__main__': main()
