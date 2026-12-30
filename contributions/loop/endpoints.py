"""Recompute the original ordered sextuple endpoints directly from pentad input."""
import termination as a
from loop import Q,Counter,clean,combinations,sign
from math import prod
def check(V):
    G,N,EP=Counter(),Counter(),Counter()
    num=0
    for t,m in V.items():
        for h in a.S:
            z=a.perm(t,h);u,v=a.pair(z)
            for k in ('4','23'):
                U,W=a.pair(a.perm(z,a.fam[k]))
                p,q,r,s,g=U/u,(1-U)/(1-u),(1-W)/(1-v),W/v,(U-W)/(u-v)
                x=(p,r,p*r*q/g,p*r*s/g,q*s/g,q*s)
                K=p*r*q*s/g
                assert prod(x)==K**3 and sum(x)==K*sum(1/i for i in x)
                coeff=m*sign(h)*a.weight[k];num+=1
                EP[u,v,U,W]+=coeff
                for i,j in combinations(range(6),2):
                    w=x[i]*x[j]/K
                    assert w!=1
                    if w==-1:continue
                    y=1/w
                    v1,sg=(w,1) if w<y else (y,-1)
                    G[v1]+=coeff*sg
                    if i<3<=j:N[v1]+=coeff*sg
    return num,len(clean(EP)),len(clean(G)),len(clean(N))
if __name__=='__main__':
    from files import read
    n,s,g,c=check(read('pentads.csv'))
    assert (n,s,g,c)==(46080,46080,0,0)
    print('PASS  ordered inputs',n,', distinct nonzero rows',s,', full and crossing endpoint residuals',g,c)
