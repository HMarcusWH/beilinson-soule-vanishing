"""Fresh calculations of the two lower bounds for the merge method,
the complete detector rows, and exact lengths. Run in a variant's input directory."""
import sys,json
from pathlib import Path
from math import lcm
from fractions import Fraction as Q
import numpy as np
from sympy import Matrix,factorint
import detect
sys.path.insert(0,str(Path.cwd()))
import check56 as c
import decode
if not __debug__:raise RuntimeError('Assertions required')
def det(g):
    a,b,u,d=g
    return a*d-u*b
def bits(g):
    return {int(i) for i,k in factorint(det(g)).items() if k%2}
def structural(G,F,e,D):
    fiber=[i for i,g in enumerate(G) if c.move(g,F[i])==c.move(G[16],F[i])]
    assert fiber==detect.FIBER
    w=e[-1];col=c.fox(G,w[3:]+w[:3]);E={}
    for i in sorted(set(i for i,g in col)):
        P,=[g for (j,g),m in col.items() if j==i and m==1]
        N,=[g for (j,g),m in col.items() if j==i and m==-1]
        E[i]=c.times(c.back(P),N)
    assert len(col)==8
    X,Y=E[16],E[132]
    assert X==(10,-27,3,-8) and Y==(1,-3,0,1)
    assert c.times(X,Y)!=c.times(Y,X)
    print('right-coset test',E)
    piv={};half={}
    for j,w in enumerate(e[:-1]):
        if len(w)!=4:continue
        assert w[:2]==w[2:]
        g=c.chrono(G,w[:2]);assert g!=c.E and c.times(g,g)==c.E
        x=bits(g);half[j]=sorted(x);v={j}
        while x and max(x) in piv:
            t,s=piv[max(x)];x^=t;v^=s
        assert x
        piv[max(x)]=x,v
    assert len(piv)==50
    x={-1};v=set()
    while x:
        t,s=piv[max(x)];x^=t;v^=s
    assert v=={42,47,53}
    assert D['names'][0]==['n'] and D['shifts'][137]==[-1]
    assert any(i==137 and Q(s) for j,i,s in D['terms'])
    print('determinant binary rank',len(piv),'unique sign subset',sorted(v))
    return half
def length(p,c,e):
    # Independent forward summaries using distance from END, not prefix.
    a=[]
    for op,*v in p['old']:
        if op=='g':n=1
        elif op=='m':n=sum(a[i] for i in v)
        elif op=='i':n=a[v[0]]
        else:assert op=='p';n=a[v[0]]*v[1]
        a.append(n)
    h=[a[j] for j in p['conjugators']];r=len(h);K=[2*l+2 for l in h]
    def cat(seq):
        n=0;x=[0]*r;y=[0]*r
        for b,t,z in seq:
            for j in range(r):
                y[j]+=x[j]*b+z[j]
                x[j]+=t[j]
            n+=b
        return n,x,y
    def rev(obj):
        n,t,z=obj
        return n,t,[v*(n-w)-u for v,w,u in zip(t,K,z)]
    T=[]
    for op,*v in p['new']:
        if op=='g':
            j=v[0]-1;obj=K[j],[int(i==j) for i in range(r)],[0]*r
        elif op=='m':obj=cat(T[i] for i in v)
        elif op=='i':obj=rev(T[v[0]])
        else:
            assert op=='p'
            n,t,z=T[v[0]];u=v[1]
            obj=n*u,[u*x for x in t],[u*y+(u*(u-1)//2)*x*n for x,y in zip(t,z)]
        T.append(obj)
    def sym(i):
        w=T[p['spelling'][abs(i)-1]]
        return rev(w) if i<0 else w
    C=[sum(1 if c['names'][abs(i)-1][0]=='s' else sym(i)[0] for i in w) for w in c['cycles']]
    V=[rev(cat(sym(i) for i in w)) for w in c['shifts']]
    n=lcm(*(Q(q).denominator for _,_,q in c['terms']))
    lens=list(map(len,e[:-1]))
    for j,idx in enumerate(p['order']):
        total=sum(V[m][1][j]*C[i]*abs(int(Q(q)*n))+2*V[m][2][j] for i,m,q in c['terms'])
        lens[idx]=2*n*len(e[idx])+2*(total+2*h[j])+4
    return lens
def pretest():
    detect.MOD=1009
    rng=np.random.default_rng(128)
    for sz in (1,5,11,60):
        ident=np.arange(sz),np.zeros(sz,dtype=np.int64)
        w=rng.permutation(sz),rng.integers(0,1009,size=sz)
        for t in range(-19,20):
            z=ident
            for i in range(abs(t)):z=detect.product(z,w if t>=0 else detect.inverted(w))
            assert all(np.array_equal(a,b) for a,b in zip(z,detect.power(w,t)))
    print('156 signed power checks')
def main(mode):
    p=c.load('programs');etc=c.load('changes');e=c.load('solution')['words']
    _,G,F,_,R,_=c.read_stress()
    pretest()
    data=dict(order=p['order'],classes=structural(G,F,e,etc))
    sizes=length(p,etc,e)
    words=decode.Packet()
    assert sizes==[words.word(j).n for j in range(56)]
    print('original letter counts by changed index in program order')
    for j in p['order']:
        n=sizes[j];print(j,n if n<10**90 else str(len(str(n)))+' digits')
    print('largest length digits',len(str(max(sizes))))
    data['raw_lengths']=list(map(str,sizes))
    data['detectors']={}
    for prime in ([59,73,151] if mode=='original' else [59]):
        a,_,v=detect.run(prime,verbose=False)
        r=v.shape[0]
        minor=int(Matrix(v[:,:r].tolist()).det()%1009)
        assert minor!=0
        if mode=='original':assert minor=={59:429,73:73,151:610}[prime]
        print('P1 prime',prime,'point',a,'rank',r,'leading minor mod 1009',minor)
        data['detectors'][prime]=dict(point=a,det_mod_1009=minor,rows=v.tolist())
    Path('results.json').write_text(json.dumps(data,indent=1)+'\n')
    print('PASS',mode)
if __name__=='__main__':main(sys.argv[1])
