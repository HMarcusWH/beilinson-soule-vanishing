"""Finite witness search on the actual QQ(T) labels. Import this from a driver.
A chain is a list of (rational coefficient, checked ordered configuration).
Each move is a pair (new, old) of configurations with equal ordered endpoints.
"""
from fractions import Fraction as Q
import sympy as sp
from replay import (T, F, check, pentad, line, g, avg, endpoint, cross, internal, ev,
                    neg, restore, push, add)

def column(u,v,a,b):
    return pentad(g(a,b)*u,v),pentad(u,v)

def two_moves(u,v,x,y):
    # All cross-pairs must be admissible, automatic when the two residues match.
    mid=pentad(x,v)
    return [(pentad(x,y),mid),(mid,pentad(u,v))]

def test_span(target,columns):
    """For sparse row dictionaries return exact weights or a normalized separator."""
    names=sorted(set(target).union(*(set(c) for c in columns)),key=str)
    A=sp.Matrix(len(names),len(columns),lambda i,j:columns[j].get(names[i],0))
    y=sp.Matrix(len(names),1,lambda i,j:target.get(names[i],0))
    if not target: return [Q(0)]*len(columns),None
    # Row reduction on the transpose gives the obstruction if the last column adds rank.
    if len(A.row_join(y).rref()[1])>A.rank():
        for f in A.T.nullspace():
            if (n:=(f.T*y)[0]):
                f=f/n
                assert (f.T*y)[0]==1 and f.T*A==sp.zeros(1,A.cols)
                return None,{a:Q(x) for a,x in zip(names,f) if x}
        raise ArithmeticError("no separator found")
    x,free=A.gauss_jordan_solve(y)
    x=x.subs({v:0 for v in free})
    assert A*x==y
    return list(map(Q,x)),None

def solve(start,moves,nine=cross):
    """Given N(start)=0, either solve or return a separator against these moves only."""
    from replay import edges
    nine=list(nine)
    if not (set(nine)<=set(edges) and len(set(nine))==len(nine)==9 and
            all(sum(i in e for e in nine)==3 for i in range(6))):
        raise ValueError("nine must be a cubic graph on vertices 0 through 5")
    six=[ij for ij in edges if ij not in nine]
    start=list(start); moves=list(moves)
    for _,C in start: check(C)
    if push(start,nine): raise ValueError("the incoming nine-label vector must vanish")
    for new,old in moves:
        check(new); check(old)
        if endpoint(new)!=endpoint(old): raise ValueError("move changes the endpoint")
    y=push(start,six)
    weights,f=test_span(y,[push([(1,new),(-1,old)]) for new,old in moves])
    if f is not None: return dict(status="enlarge",dual=f)
    out=start.copy()
    for x,(new,old) in zip(weights,moves):
        if not x: continue
        out.extend([(-x,new),(x,old)])
        out.extend((x*m,C) for m,C in restore(new,old,nine))
    assert ev(out)==ev(start) and not push(out,six) and not push(out,nine)
    return dict(status="solved",weights=weights,chain=out)

if __name__=="__main__":
    u,v=line(2,11),line(5,19)
    move=column(u,v,2,5)
    new,old=move
    base=[(1,old),(1,pentad(v,u))]
    # A nonzero endpoint plus a planted, nonzero residual.
    start=[(m*r,X) for m,C in base for r,X in avg(C)]
    start += [(1,new),(-1,old)] + neg(restore(new,old))
    assert ev(start) and push(start,internal)
    first=solve(start,[])
    assert first['status']=='enlarge'
    second=solve(start,[column(u,v,3,7),move])
    assert second['status']=='solved' and second['weights']==[0,1]
    print("PASS  sparse solver rejected the empty dictionary, then found weights",[str(c) for c in second['weights']])
    print("PASS  endpoint unchanged and both partial vectors zero")
