"""Exact conjugate gradients on the old cycles. The only input is z.
python3 -B solve.py functions [cycle.json] > solution.json
python3 -B solve.py gaussian  [cycle.json] > solution.json
"""
import sys,json
from math import gcd
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
if len(sys.argv) not in (2,3) or sys.argv[1] not in ('functions','gaussian'):
    raise SystemExit(__doc__)
G=sys.argv[1]=='gaussian'
base=Path(__file__).resolve().parent
if G:base=base/'rational'
sys.path.insert(0,str(base))
from raw import S,E,cells,sparse,lap,boundary,prism
size=134 if G else 80
def dot(x,y):
    return sum(a*y.get(k,0)for k,a in x.items())
def linear(a,x,b,y):
    v={k:a*m for k,m in x.items()}
    for k,m in y.items():v[k]=v.get(k,0)+b*m
    return sparse(v)
def divide(x,c):
    assert c>0 and all(n%c==0 for n in x.values())
    return {k:n//c for k,n in x.items()}
def solve(z):
    if boundary(z):raise ValueError('input is not a cycle')
    # x/d is the iterate. r/d is its residual. p is a rescaled search direction.
    x={};d=1;r=p=z
    for j in range(size+1):
        if not r:
            assert lap(x,E)=={k:d*m for k,m in z.items()}
            w={k:-m for k,m in prism(x,E).items()}
            assert not boundary(x) and boundary(w)=={k:d*m for k,m in z.items()}
            return j,d,x,w
        assert j<size
        v=lap(p,E)
        a,b=dot(r,p),dot(p,v)
        assert a and b>0
        x=linear(b,x,a,p);r=linear(b,r,-a,v);d*=b
        c=gcd(d,*x.values(),*r.values())
        x=divide(x,c);r=divide(r,c);d//=c
        if r:
            u=linear(b,r,-dot(r,v),p)
            p=divide(u,gcd(*u.values()))
def pack(x):return [[list(k),n]for k,n in sorted(x.items())]
A=cells(S)
if len(sys.argv)==2:
    # Take the first kernel vector directly, before applying any transport.
    data=json.loads((base/'basis.json').read_text())[0]
else:data=json.loads(Path(sys.argv[2]).read_text())
assert all(type(i)==type(m)==int and 0<=i<len(A) and m for i,m in data)
z={A[i]:m for i,m in data}
assert len(z)==len(data)
j,d,x,w=solve(z)
print(sys.argv[1],len(z),'input cells,',j,'steps, denominator',d,'support',len(w),'complete boundary verified',file=sys.stderr)
json.dump(dict(old=data,denominator=d,preimage=pack(x),prism=pack(w),iterations=j),sys.stdout,separators=(',',':'))
