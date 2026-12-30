from flux import *
from random import Random
from itertools import combinations_with_replacement
rng=Random(311270)
def noise(X):
    return X.chain((tuple(rng.randint(-6,6)for i in range(3)),(0,1,2),Q(rng.randint(-5,5),rng.randint(1,8)))for j in range(18))
def test():
    count=fail=0
    for basis in [[],[(1,0)],[(0,-2)],[(3,4)],[(1,0),(0,1)],[(2,0),(0,3)],[(3,2),(4,1)],[(2,-1),(3,5)]]:
        X=Torus(basis)
        for _ in range(16):
            c=noise(X)
            z=X.d(c)
            assert not X.d(z) and not X.flux(z) and X.fill(z)==(c,0)
            count+=1
            if len(basis)==2:
                p=X.plane(-4);q=X.plane(6)
                assert not X.d(p) and X.flux(p)==1
                defect=plus((Q(-4,7),p),(1,z))
                assert X.fill(defect)==(None,Q(-4,7))
                assert X.d(X.fill(plus((1,defect),(Q(4,7),q)))[0])==plus((1,defect),(Q(4,7),q))
                fail+=1
        try:X.fill(X.chain([((0,0,0),(0,1),1)]))
        except ValueError:pass
        else:raise AssertionError('open face accepted')
    print('PASS',count,'independent recoveries,',fail,'nonzero obstructions and cancellations, 8 open faces rejected')
    # Never identify a self-loop as a leaf. Parallel edges carry an opposite flow.
    assert forest_order([(0,0)])[1]==[0]
    assert not divergence([(0,1),(0,1)],[1,-1])
    assert not divergence([(0,1),(1,2),(2,0)],[1,1,1])
    assert divergence([(0,1),(1,2),(2,0)],[1,1,-1])
    e0=Torus([(2,0),(0,3)]);e1=Torus([(1,0),(0,1)])
    assert e0.flux(e0.plane())==e1.flux(e1.plane())==1
    assert not divergence([(0,1),(1,0)],[e0.flux(e0.plane()),e1.flux(e1.plane())])
    count=trees=0
    for n in range(1,6):
        for edges in combinations_with_replacement(list(combinations_with_replacement(range(4),2)),n):
            # Independent test by component count.
            col=list(range(4))
            for x,y in edges:
                a,b=col[x],col[y]
                col=[a if t==b else t for t in col]
            order,core=forest_order(edges)
            assert sorted(order+core)==list(range(n))
            assert (not core)==(n==4-len(set(col)))
            trees+=int(not core);count+=1
    print('PASS',count,'labelled multigraphs,',trees,'forests, including isolated vertices in the component count')
    # Two distinct involutions l -> -l and l -> -l-p on a torsion-free line.
    for p in [1,2,3,7]:
        edges=[(x,-x-d)for d in (0,p)for x in range(-25,26)if -25<=-x-d<=25 and x < -x-d]
        assert not forest_order(edges)[1]
    # The corresponding finite cyclic model can close up.
    edges=[(x,(-x-d)%12)for d in (0,4)for x in range(12)if x<(-x-d)%12]
    assert forest_order(edges)[1]
    print('PASS two matching test and torsion control')
if __name__=='__main__':test()
