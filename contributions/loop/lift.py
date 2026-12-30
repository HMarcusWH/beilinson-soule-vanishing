"""Generate the signed lift via the verified 424-cell input. Stream sequentially.
The state of termination.X is scoped to the current cell. Do not interleave
iterators. Avoid exhausting the full stream unless you need every summand.
"""
import termination as base
import split
import triangles
from files import read
def stream():
    old=base.X
    try:
        for t,n in read('filling.csv').items():
            base.X=t
            for record in split.solution():
                a=list(record)
                i=1 if a[0]=='four' else 2
                a[i]*=n
                yield tuple(a)
            base.prepare.cache_clear();split.choose_s.cache_clear()
    finally:base.X=old
def sample():
    from decode import decode,validate
    g=stream();t=next(g)
    m,x,K=next(decode(t));validate(x,K)
    g.close()
    print('PASS  decoded a signed summand from the first six-tuple and verified norm, balance and all residues')
    old=base.X
    try:
        base.X=next(iter(read('filling.csv')))
        triangles.run()
        G,N,_=split.data()
        assert split.endpoint_count(G)==split.endpoint_count(N)==0
        t,L,D,scale=split.plan(G,N)
        count=sum(1 for _ in split.cuts(t,L,scale))
        print('PASS  first six-tuple full relative baseline closed,',count,'four-cut blocks')
    finally:base.X=old
if __name__=='__main__':sample()
