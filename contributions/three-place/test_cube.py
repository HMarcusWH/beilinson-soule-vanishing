"""Finite test of the top-chain criterion on a formal incidence diagram.
Use the subcomplex spanned by plane classes and the slabs between them.
This is not asserted to be the quotient of a particular function field.
"""
from flux import *
def fold(X,z,period):
    def reduce(v):
        x,y=X.base(*v[:2])
        return x,y,sum(v)%period-x-y
    return X.chain((reduce(v),I,c)for (v,I),c in z.items())
def check():
    # Two parallel edges, with circulation +1,-1. Their source planes
    # cancel. Their target planes project to a common quotient level.
    # A shift by a full period can leave a nonzero top cycle.
    assert not divergence([('s','t'),('s','t')],[1,-1])
    tests=0
    for basis in [((1,0),(0,1)),((2,0),(0,3)),((3,2),(4,1))]:
        X=Torus(basis)
        for period in (2,3,7):
            p=X.plane()
            for k in (-2,-1,0,1,2):
                q=X.plane(period*k)
                assert fold(X,p,period)==fold(X,q,period)
                t,fail=X.fill(plus((1,p),(-1,q)))
                assert not fail and X.d(t)==plus((1,p),(-1,q))
                y=fold(X,t,period)
                assert not fold(X,X.d(y),period)
                assert bool(y)==bool(k)
                assert sum(y.values())==-period*k
                tests+=1
    print('PASS',tests,'formal periodic slab checks. Zero incidence can leave a nonzero projected cube cycle.')
if __name__=='__main__':check()
