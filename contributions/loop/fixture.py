"""Generate the test instance. The solver below receives only pentads.
This fixture is engineered to have a surface-type relation and nontrivial
projective gluing. It is not a discovery of a new nonzero homology class.
"""
from loop import *
def prism(V,W):
    return chain(((-1)**i,V[:i+1]+W[i:]) for i in range(len(V)))
def tube(t,g,h,anchor):
    A=apply(g,t);B=apply(h,t)
    return lin(*[( (-1)**i,lin((1,prism(omit(A,i),omit(anchor,i))),(1,prism(omit(anchor,i),omit(B,i))))) for i in range(4)])
def example():
    a=mat(1,3,0,1);b=mat(1,0,3,1)
    K=mul(a,mul(b,mul(inv(a),inv(b))))
    h=mat(K[0]+2,K[1],K[2],K[3]+2)
    c,e=(mul(h,mul(g,inv(h))) for g in (b,a))
    G=[a,b,c,e]
    rel=[[-4,-3,4,3,-2,-1,2,1]]
    D=fox(G,rel)
    t=tuple(map(Q,(7,29,53,211)))
    F=[]
    for j,row in enumerate(D):
        g,H=sorted(row.keys(),key=row.get)
        F.append(tube(t,g[1],H[1],tuple(Q(4241+17*j+i*i*511+3*i*j+i**5) for i in range(4))))
    assert boundary(F)==operator(D,[d(single(*t))])
    return cone(Q(1151),delta(G,F))
if __name__=='__main__':
    from files import save
    save('pentads.csv',example())
