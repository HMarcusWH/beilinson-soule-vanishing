"""Independent validation of inversion.json. Use rational symmetric-algebra ranks
via SymPy DomainMatrix and direct affine tests with a fixed source pair.
"""
from fractions import Fraction as F
import json
from itertools import permutations, combinations
from sympy import QQ
from sympy.polys.matrices import DomainMatrix

def mat(rows,n):
    r={j:{i:QQ(x.numerator,x.denominator) for i,x in v.items() if x} for j,v in enumerate(rows)}
    return DomainMatrix({i:w for i,w in r.items() if w},(len(rows),n),QQ)
def unpack(cols):
    return {tuple(v['indices']):F(v['coefficient']) for v in cols}
def mult(a,b):
    return {i:sum(x*b.get(j,0) for j,x in row.items()) for i,row in a.items()}
def parity(seq):
    return (-1)**sum(seq[i]>seq[j] for i in range(len(seq)) for j in range(i+1,len(seq)))
def system(P,k):
    basis=list(combinations(range(len(P)),k)); index={v:i for i,v in enumerate(basis)}
    rel=[]; d={q:{} for q in combinations(range(len(P)),k-1)}
    for j,w in enumerate(basis):
        t=[P.index(None if P[v]==0 else 0 if P[v] is None else 1/P[v]) for v in w]
        r={j:1}; l=index[tuple(sorted(t))]; r[l]=r.get(l,0)+parity(t);rel.append(r)
        for i in range(k): d[w[:i]+w[i+1:]][j]=(-1)**i
    free=set(basis)
    while free:
        t=min(free); finite=[P[x] for x in t if P[x] is not None]; a,b=finite[:2]
        row={}; zero=False
        for c,e in permutations(P[1:],2):
            vals=[None if P[x] is None else c+(P[x]-a)*(e-c)/(b-a) for x in t]
            if any(x not in P for x in vals):continue
            u=[P.index(x) for x in vals]; w=tuple(sorted(u)); j=index[w]
            if j in row and row[j]!=parity(u):zero=True
            row[j]=parity(u); free.discard(w)
        if not zero:rel.append(row)
    return index,rel,d
def calc(names,z,dual=None,lift=None,base=None):
    P=[None if v=='oo' else F(v) for v in names]
    ix,c,d=system(P,3); jx,b,e=system(P,4)
    t={ix[u]:v for u,v in z.items()}
    assert not any(mult(dict(enumerate(c+list(d.values()))),t).values())
    W=mat(c+list(d.values()),len(ix)).nullspace()
    V=mat(b,len(jx)).nullspace()
    R=V.matmul(mat(list(e.values()),len(jx)).transpose())
    assert R.vstack(W).rank()==W.shape[0]
    if dual is not None:
        assert sum(v*z.get(u,0) for u,v in dual.items())==1
        assert R.matmul(mat([{ix[u]:v for u,v in dual.items()}],len(ix)).transpose()).is_zero_matrix
    if lift:
        l={jx[u]:v for u,v in lift.items()}
        assert not any(mult(dict(enumerate(b)),l).values())
        assert {k:v for k,v in mult(e,l).items() if v}==z
    r=R.rank()
    if base is None: return W.shape[0],r,[{q:w[i] for q,i in ix.items() if w[i]} for w in W.to_list()]
    return W.shape[0],r,R.vstack(mat([{ix[q]:v for q,v in w.items()} for w in base],len(ix))).rank()-r
if __name__=='__main__':
    data=json.load(open('inversion.json'));z=unpack(data['target'])
    a,b,base=calc(data['points'],z,unpack(data['original_separator']))
    assert (a,b)==(31,30); print('Base and separator verified',a,b)
    for k,item in data['extensions'].items():
        obs=calc(item['points'],z,lift=unpack(item.get('lift',[])),base=base)
        assert obs==(item['new_target_dimension'],item['new_image_rank'],item['old_gap_remaining'])
        print('Checked extension',k,obs)
