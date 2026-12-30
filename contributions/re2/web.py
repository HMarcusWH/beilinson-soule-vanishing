"""Independent reconstruction of Exterior §9. Exact rational jet computation."""
import itertools as it,json
import sympy as s
from encabulator_mcp import linear as L
if not __debug__:raise RuntimeError("Run without -O")
u,v,z=s.symbols('U V z')
x=2+u*z;y=3+(u+v)*z
N=6
def jet(q):
    text=s.series(q,z,0,N+1).removeO().subs(z,1).expand()
    return s.Poly(text-text.subs({u:0,v:0}),u,v)
def power(h,k):
    q=s.Poly(1,u,v)
    for i in range(k):
        q=s.Poly.from_dict({m:t for m,t in (q*h).terms() if sum(m)<=N},(u,v))
    return q.as_dict()
base=list(map(jet,[x,y,x/y,(1-x)/(1-y),x*(1-y)/(y*(1-x))]))
def data(lam):
    fun=base[:];fun[4]+=s.Poly(u**2*lam,u,v)
    return [[None]+[power(f,k) for k in range(1,N)] for f in fun]
def matrix(n,D):
    mono=[(b,a-b) for a in range(1,n+1) for b in range(a+1)]
    rows=sorted(((m,k) for m,k in it.combinations(mono,2) if sum(m+k)<=n),
                key=lambda mk:(sum(mk[0]+mk[1]),sum(mk[0]),mk[0],sum(mk[1]),mk[1]))
    cols=[(a,b,i) for a,b in sorted(it.combinations(range(1,n),2),key=lambda p:(sum(p),p))
          if a+b<=n for i in range(5)]
    def val(m,k,a,b,i):
        h,g=D[i][a],D[i][b]
        return h.get(m,0)*g.get(k,0)-g.get(m,0)*h.get(k,0)
    return s.Matrix([[val(*mk,*ab) for ab in cols] for mk in rows])
def encode(M):
    return {'rows':M.rows,'columns':M.cols,
            'entries':sorted([[i,j,str(x)] for (i,j),x in M.todok().items()])}
def main():
    report=[];M4=[]
    for z0 in (0,1,-1,s.Rational(1,36),2):
        D=data(z0)
        for n,nrows,ncols in [(3,7,5),(4,18,10),(5,40,20),(6,73,30)]:
            M=matrix(n,D)
            assert M.shape==(nrows,ncols)
            if n==4:M4.append(M)
            m=encode(M)
            r=L.linear_rank(matrix=m,detail=True)
            assert r['verified'] and r['rank']==ncols-int(n==3 or z0==0)
            report.append(dict(lam=str(z0),order=n,rank=r['rank'],matrix=m,proof=r['certificate']))
    c=s.Matrix([36,-4,-2916,2304,729])
    B=M4[0][:7,:5];D=M4[0][7:,5:];U=M4[0][7:,:5];V=M4[1][7:,:5]-U
    assert B*c==s.zeros(7,1)
    for t,M in zip((0,1,-1,s.Rational(1,36),2),M4):
        assert M==B.row_join(s.zeros(7,5)).col_join((U+t*V).row_join(D))
    I=s.eye(11);A=D.row_join(I[:,[4,5,6,8,9,10]])
    a,b=A.inv()*U*c,A.inv()*V*c
    assert a==s.Matrix([36,-s.Rational(20,9),2916,0,s.Rational(3645,2)]+[0]*6)
    assert b==s.Matrix([-72,-s.Rational(20,3),34992,-27648,s.Rational(24057,2),
                       0,-72,288,0,-36,144])
    w=s.Matrix([0,-2,8,0,-1,4])
    assert b[5:,:]==36*w and s.eye(6)[:,[0,1,2,3,5]].row_join(w).det()!=0
    assert B[:,:4].rank()==4
    solves=[]
    for k in (0,1):
        m=encode(D);rhs=list(map(str,-(U+k*V)*c))
        ans=L.linear_solve(matrix=m,rhs=rhs,detail=True)
        assert ans['verified']
        assert ans['verdict']==('solution' if k==0 else 'inconsistent')
        print('order-four extension',k,ans.get('verdict'),file=__import__('sys').stderr)
        solves.append(dict(lam=k,matrix=m,rhs=rhs,answer=ans))
    print(json.dumps(dict(jets=report,base=list(map(str,a)),variation=list(map(str,b)),lift=solves)))
if __name__=='__main__':main()
