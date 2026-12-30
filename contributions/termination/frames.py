"""Recompute the target maps by cross multiplication and print raw box templates.
All frame tags are injective integers for points of P^1(Q), including infinity.
"""
from termination import *
from pathlib import Path
def run():
    names={q:i for i,q in enumerate(X+Y)}
    with open('frames.tsv','w') as f:
        print("deleted","perm","difference_mask","weight","bad_omit_mask","target_ids",sep='\t',file=f)
        for j in range(6):
            x=omit(X,j)
            for p in S:
                z=perm(x,p)
                for J in subsets(I,3):
                    b,B=prepare(x,p,J)
                    # Direct check on every ordered deletion, including all
                    # exceptional faces. Equality is tested over QQ.
                    assert len(set(b))==5
                    for i in I:
                        old,new=omit(z,i),omit(b,i)
                        assert cr(old)==cr(new)
                    mask=sum(1<<k for k in J)
                    bad=sum(1<<i for i in I if omit(I,i) in B)
                    tags=','.join(str(names.setdefault(a,len(names))) for a in b)
                    print(j,''.join(map(str,p)),mask,4*(-1)**j*bt[p],bad,tags,sep='\t',file=f)
    with open('points.tsv','w') as f:
        for x,i in names.items():print(i,'inf' if x is None else str(x),sep='\t',file=f)
    print("PASS  verified 11520 box templates and",len(names),"distinct point IDs")
if __name__=='__main__':run()
