"""Nonzero boundary, nonzero image, high incidence. Work in a cyclic group.
Uses three slots all carrying the same translation, and three true words.
"""
from loop import *
if not __debug__:raise RuntimeError('Assertions required')
U=mat(1,1,0,1)
def z(x,k=1):return move(mat(1,k,0,1),x)
def R(t):
    x,y,v=t
    return [lin((1,x),(1,z(y)),(1,v),(1,z(v))),lin((1,y),(1,z(v,2))),v]
def Ri(t):
    a,b,v=t
    y=diff(b,z(v,2))
    return [lin((1,a),(-1,z(y)),(-1,v),(-1,z(v))),y,v]
def A(t):
    a,b,v=R(t)
    h=diff(a,z(a));k=lin((1,b),(1,z(b)))
    return [lin((1,h),(1,z(k,2))),lin((1,z(h)),(1,k),(1,z(k,3)))]
# The maps in A are sums of shifts. A marker point recovers all coefficients.
def words():
    cols=[]
    for j in range(3):
        t=[{} for _ in range(3)];t[j]={(Q(0),):1}
        w=[]
        for i,col in enumerate(A(t)):
            for (p,),n in sorted(col.items()):
                r=int(p);assert r==p and r>=0
                u=[1]*r+[i+2,-1]+[-1]*r
                if n<0:u=[-a for a in reversed(u)]
                w+=u*abs(n)
        cols.append(w)
    return cols
G=[U]*3
D=fox(G,words())
a=single(0,2,7,9);b=single(1,4,10,16);v=single(0,8,11)
T=Ri([d(a),d(b),v]);assert R(T)==[d(a),d(b),v]
F=A(Ri([a,b,{}]));F=[lin(*[(-1,y) for y in F])]+F
assert not delta(G,F) and operator(D,T)==boundary(F)
assert any(boundary(T)) and any(boundary(F)) and not any(operator(D,boundary(T)))
# Construct from T alone, retaining the zero column in diagonal coordinates.
Q0=Ri([{},{},R(T)[2]])
assert boundary(Q0)==boundary(T) and not any(operator(D,Q0))
assert max(map(len,D))>4
print('PASS cyclic Fox example, true word lengths',list(map(len,words())),
      'row widths',list(map(len,D)),'nonzero boundary and nonzero target')
