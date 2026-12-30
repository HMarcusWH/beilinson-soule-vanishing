from pathlib import Path
import json
import sys
sys.path.insert(0,str(Path(__file__).parent))
from secant_blocks import *
def verify_support():
    # Independently build the 15 rational functions in the statement.
    one=(cn(1),cn(1))
    two=(cn(2),cn(1))
    def add(a,b):
        return esub(a,(neg(b[0]),b[1]))
    def m(a,b):
        return etimes(a,b[::-1])
    S=menus([3]*3)
    x,y,u=coords()
    for r in [x,y,u]:
        insert(S,m(etimes(r,r),esub(r,one)))
        f=add(r,one)
        insert(S,m(add(r,two),etimes(f,f)))
        insert(S,esub(esub(({},cn(1)),etimes(two,r)),one))
    for f in [y,etimes(x,y),m(add(x,one),add(y,one)),m(add(u,one),add(y,one)),m(x,u),m(y,u)]:
        insert(S,esub(one,f))
    assert len(S)==54
    obj=json.loads((Path(__file__).parent/'proofs/lifts.data').read_bytes())
    L=[tuple({int(i):b for i,b in z.items()} for z in v) for v in obj['labels']]
    assert len(L)==54
    assert {lookup(S,x) for x in L}==set(range(54))
    # Identify the two exceptional triples independently from the secant table.
    def step(v):
        return minus(bd(line((0,)+v)))
    def diff(t,w):
        return em(step(t),step(w))
    E1=diff((8,14,20),(10,14,20))
    E2=diff((6,12,18),(8,16,22))
    W=[{tuple(row[:-1]):row[-1] for row in r['cycle']} for r in obj['witnesses']]
    assert all(v in W or neg(v) in W for v in [E1,E2])
    A=mid([3]*3)
    D=diag(L[:24])
    assert rank(D['S']+A['Z'])==266 and rank(D['S']+A['Z']+[E1,E2])==268
    print("54 labels and both exceptional representatives checked")
if __name__=="__main__":
    verify_support()
