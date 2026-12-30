"""Bypass a pair of illegal elliptic six-lists. Only their mixed faces are used.
The rationality argument for the five admissible columns is in the brief.
"""
import json,sys
from itertools import combinations
from collections import Counter
import sympy as sp
from encabulator_mcp import linear as L
if not __debug__:raise RuntimeError('Run without -O')
def omit(z,i):return z[:i]+z[i+1:]
def boundary(z):return {omit(z,i):(-1)**i for i in range(len(z))}
def add(c,b,t):
    for k,v in b.items():c[k]+=t*v
def main():
    x,y=sp.symbols('x y')
    assert sp.discriminant(x**3-x+1,x)==-23
    v=[None,sp.S(0),sp.S(1),x,y]
    def R(a,b,c,d):
        return sp.cancel((d-b)/(c-b) if a is None else (d-b)*(c-a)/((d-a)*(c-b)))
    ratios=[R(*omit(v,i)) for i in range(5)]
    def norm(e):
        p,q=sp.fraction(sp.cancel(e))
        return sp.rem(p,y**2-x**3+x-1,y),sp.rem(q,y**2-x**3+x-1,y)
    for c in ratios:
        for a in [0,1]:
            n,d=norm(c-a)
            assert n!=0 and d!=0
    alpha=('inf','0','1','x','y')
    # Both illegitimate pure faces disappear before forming any star.
    target=Counter()
    for z,eps in [('u',1),('v',-1)]:add(target,boundary(alpha+(z,)),eps)
    target={k:v for k,v in target.items() if v}
    assert len(target)==10 and alpha not in target
    six=[omit(alpha,i)+('u','v') for i in range(5)]
    A=[boundary(Y) for Y in six]
    rows=sorted(set().union(*A,target))
    rhs=[target.get(r,0) for r in rows]
    assert len(rows)==20
    out=[]
    for keep in (5,4):
        M=dict(rows=len(rows),columns=keep,entries=[[i,j,A[j][row]] for i,row in enumerate(rows)
               for j in range(keep) if row in A[j]])
        rank=L.linear_rank(matrix=M,detail=True)
        ans=L.linear_solve(matrix=M,rhs=rhs,detail=True)
        assert rank['verified'] and rank['rank']==keep and ans['verified']
        if keep==5:assert ans['certificate']['certificate']['solution']==[[i,str((-1)**(i+1))] for i in range(5)]
        else:assert ans['verdict']=='inconsistent'
        out.append(dict(matrix=M,rank=rank,solve=ans))
        print(len(rows),keep,ans['verdict'],file=sys.stderr)
    print(json.dumps(dict(ratios=list(map(str,ratios)),columns=six,rows=rows,rhs=rhs,cases=out)))
if __name__=='__main__':main()
