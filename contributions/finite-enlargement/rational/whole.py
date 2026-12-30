"""Verify the full old cycle space and all sides of the prism.
No linear algebra package or choice of particular filling is needed.
"""
from raw import *
from pathlib import Path
import json
def rank(cols,p=1009):
    piv={}
    for col in cols:
        a={r:n%p for r,n in col.items()if n%p}
        while a:
            i=min(a);n=a[i]
            if i not in piv:
                s=pow(n,-1,p)
                piv[i]={r:(s*b)%p for r,b in a.items()}
                break
            for r,b in piv[i].items():
                t=(a.get(r,0)-n*b)%p
                if t:a[r]=t
                else:a.pop(r,None)
    return len(piv)
def mixed(vs,x):
    z=Counter()
    for c,m in x.items():
        for b,n in vs[c].items():z[b]+=n*m
    return sparse(z)
def evaluate():
    A=cells(S);oldset=set(A)
    assert prod(len(L[i])for i in S)==len(A)*16
    for i in S:
        for a,b in product(L[i],E):
            assert across(neg(a),b) in E
            assert across(a,across(neg(a),b))==b
            assert nf((a,b))==nf((across(neg(a),b),neg(across(b,neg(a)))))
    # Every old slot is actually available. Every new direction has a word.
    for a in E:
        assert nf(tuple(slot(i)for i in reversed(spelling(a))))==(a,)
    print('neighbour spellings',sorted(Counter(map(lambda a:len(spelling(a)),E)).items()))
    paths=reach(S,E)
    assert len(paths)==len(A)*16
    print('marked cubes reached',len(paths),'depth from first',max(map(len,paths.values())))
    D={c:boundary({c:1}) for c in A}
    P={c:prism({c:1},E) for c in A}
    B={c:boundary(P[c]) for c in A}
    J={c:lap({c:1},E) for c in A}
    for c in A:
        assert not boundary(D[c]) and not boundary(B[c])
        assert B[c]==minus(prism(D[c],E),J[c])
    assert all(v.get(c,0)==J[c].get(b,0)for b,v in J.items()for c in A)
    d=rank(D.values())
    basis=[{A[i]:m for i,m in row}for row in json.loads(Path('basis.json').read_text())]
    assert all(not mixed(D,x)for x in basis)
    assert rank(basis)==len(basis)==len(A)-d
    print('C4',len(A),'boundary rank',d,'exact H4 dimension',len(basis))
    images=[]
    for x in basis:
        y=mixed(J,x);images.append(y)
        assert not mixed(D,y)
        assert not minus(mixed(B,x),{k:-n for k,n in y.items()})
    assert rank(images)==len(basis)
    print('full-rank images mod 1009',len(basis),'exact zero side residuals for every basis vector')
    x=min(basis,key=len);y=mixed(J,x);p=mixed(P,x)
    assert y and boundary(p)=={k:-n for k,n in y.items()}
    f=next(iter(p));bad=p.copy();del bad[f]
    err=minus(boundary(bad),boundary(p))
    assert any(k not in oldset for k in err)
    print('old witness',len(y),'cells, solution seed',len(x),'prism support',len(p),'drop one prism cell gives',sum(k not in oldset for k in err),'new faces')
    # The canonical certificate's C uses exactly the above nonzero old cycle.
    from actual import expand
    def old_input(name):
        data=json.loads(Path(name).read_text())
        assert data['slots']==list(allslots) and data['old']==len(allslots)-1
        points=[tuple(w) for w in data['points']]
        def chain(v):return {tuple(points[i]for i in a):m for m,*a in v}
        C=chain(data['C'])
        assert C==expand(lift(y))
        return C,list(map(chain,data['F'])),data['R'],list(map(chain,data['T']))
    assert old_input('fox.json')==old_input('square.json')
    print('PASS both pentad witnesses encode the same nonzero cubical class and same old input')
if __name__=='__main__':evaluate()
