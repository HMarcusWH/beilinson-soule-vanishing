from cubes import *
import sympy as sy
S=(1,2,3,4);E=L[5];A=cells(S);M=[boundary({c:1}) for c in A]
rows=sorted(set().union(*M))
def matrix(rows,cols):
 k={a:i for i,a in enumerate(rows)}
 return sy.polys.matrices.DomainMatrix.from_dok({(k[a],j):sy.ZZ(m) for j,d in enumerate(cols) for a,m in d.items()},(len(rows),len(cols)),sy.ZZ)
D=matrix(rows,M)
print(len(A),len(rows))
N=D.nullspace()
print('kernel',N.shape)
v=[{A[i]:int(t) for i,t in a.items()} for a in N.to_sparse().rep.values()]
def prim(w):
 from math import gcd
 g=gcd(*w.values())
 return {a:b//g for a,b in w.items()}
v=[prim(x) for x in v]
print('min,max support',min(map(len,v)),max(map(len,v)),'size',max(abs(j)for x in v for j in x.values()))
assert all(not boundary(x)for x in v)
print('probes')
for x in sorted(v,key=len)[:3]:
 y=lap(x,E);p=prism(x,E)
 print('counts',len(x),len(y),len(p),len(boundary(y)),len(boundary(p)),max(map(abs,x.values())))
 assert boundary(p)=={k:-t for k,t in y.items()}
from pathlib import Path
import json
Path('basis.json').write_text(json.dumps([[[A.index(c),m]for c,m in sorted(x.items())] for x in v],separators=(',',':')))
