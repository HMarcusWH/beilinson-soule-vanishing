"""Verify the marked kernel on exact finite panels. Input is extracted source/."""
import sys,json
from collections import Counter
from pathlib import Path
from encabulator_mcp import linear as L
if not __debug__: raise RuntimeError("Run without -O")
sys.path.insert(0,str(Path(sys.argv[1]).resolve()/'roadmap'))
import reflection as f
E=f.E
def expand(base,t):
    M,X=base
    assert E.on_curve(t)
    return E.atlas(X,M,E.config(X,M,t),t)
def one(batch):
    assert len(batch)==160
    d={}
    for i,c in enumerate(batch):
        X,m,n=c[4]
        assert c[3] and m!=n
        key=(X,min(m,n),max(m,n))
        d.setdefault(key,[]).append((i,c))
    assert len(d)==80
    for (i,c),(j,b) in d.values():
        assert i//10!=j//10
        X,m,n=c[4]
        assert b[4]==(X,n,m)
        for k in (0,1,3): assert c[k]=={q:-v for q,v in b[k].items()}
    assert len(set(next(iter(c[3])) for c in batch))==80
    return batch
def compute(batches,remove=()):
    switches={};reps=[];theta=[]
    for batch in batches:
        for i,c in enumerate(batch):
            X,m,n=c[4]
            key=(X,min(m,n),max(m,n))
            j=switches.setdefault(key,len(switches))
            if j==len(reps):reps.append(c)
            sign=1 if reps[j][4]==c[4] else -1
            for k in (0,1,3):assert c[k]=={q:sign*v for q,v in reps[j][k].items()}
            if i%10==0:theta.append({})
            assert j not in theta[-1]
            theta[-1][j]=c[2]*sign
    def act(k,v):
        w=Counter()
        for j,c in v.items():
            for a,x in reps[j][k].items(): f.cancel(w,a,c*x)
        return w
    for col in theta:
        assert len(col)==10 and not act(0,col) and not act(1,col)
        bad=col.copy();bad[next(iter(col))]*=-1
        assert act(0,bad) and act(1,bad)
    theta=[v for i,v in enumerate(theta) if i not in remove]
    A=[v[0] for v in reps]; C=[v[3] for v in reps]
    records={}
    def cert(key,*parts):
        rows={}; vals=[]
        for i,part in enumerate(parts):
            for j,col in enumerate(part):
                for r,t in col.items():
                    vals.append([rows.setdefault((i,r),len(rows)), j,t])
        matrix=dict(rows=len(rows),columns=len(parts[0]),entries=sorted(vals))
        rr=L.linear_rank(matrix=matrix,detail=True)
        assert rr['verified'] and rr['rank']==rr['replay']['rank']
        records[key]=dict(matrix=matrix,certificate=rr['certificate'])
        return rr['rank']
    a=cert('rho',A); c=cert('r',C); d=cert('rho_r',A,C)
    b=cert('theta',theta); ct=cert('r_theta',[act(3,v) for v in theta])
    dim=len(reps)-d; covered=b-ct
    assert 0<=covered<=dim
    return dict(switches=len(reps),marked_rows=records['rho']['matrix']['rows'],
        moves=len(theta),rho=a,r=c,stack=d,theta=b,r_theta=ct,
        joint=dim,covered=covered,gap=dim-covered,proofs=records)
def main():
    a,b=E.example(),f.companion(595)
    other=(5214,490964058)
    aa,bb=expand(a[0],other),expand(b[0],other)
    batches=[one(f.columns(s)) for s in (a,b,aa,bb)]
    for x,y in [(a,b),(aa,bb)]:
        for k,(m,p) in x.items():
            n,q=y[k]
            assert m==n and tuple(map(f.total,p))==tuple(map(f.total,q))
            assert not set().union(*p).intersection(set().union(*q))
    cases={}
    for name,ids,remove in [('pair',[0,1],()),('omit_two',[0,1],(0,1)),
                            ('glued',[0,2],()),('double_glued',[0,1,2,3],())]:
        res=compute([batches[i] for i in ids],remove)
        cases[name]=res
        print(name,{k:v for k,v in res.items() if k!='proofs'},file=sys.stderr)
    print(json.dumps(dict(prime=f.P,auxiliaries=[[131,470250014],other],cases=cases)))
if __name__=='__main__':main()
