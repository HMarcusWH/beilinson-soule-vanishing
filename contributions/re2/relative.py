"""A relative attachment test on the 80-switch model using the saved A,T."""
import json,sys
from pathlib import Path
from encabulator_mcp import linear as L
if not __debug__:raise RuntimeError('Run without -O')
D=json.loads(Path(sys.argv[1]).read_text())['cases']['pair']['proofs']
A=D['rho']['matrix']['entries'];T=D['theta']['matrix']['entries']
old={i for i,j,c in T if j==0};assert len(old)==10
oldrows={i for i,j,c in A if j in old};assert len(oldrows)==30
def certify(entries):
    a=sorted({i for i,j,c in entries});b=sorted({j for i,j,c in entries})
    M=dict(rows=len(a),columns=len(b),entries=sorted([[a.index(i),b.index(j),c] for i,j,c in entries]))
    r=L.linear_rank(matrix=M,detail=True);assert r['verified']
    return dict(rank=r['rank'],matrix=M,certificate=r['certificate'])
def calc():
    out={}
    for name,pick in [('root',lambda x:x in old),('whole',lambda x:x<80),('fresh',lambda x:x<80 and x not in old)]:
        ar=certify([(i,j,c) for i,j,c in A if pick(j) and (name!='fresh' or i not in oldrows)])
        tr=certify([(i,j,c) for i,j,c in T if pick(i) and j<16 and (name!='root' or j==0)])
        assert ar['rank']+tr['rank']==ar['matrix']['columns']
        out[name]=dict(rows=ar,moves=tr)
        print(name,ar['matrix']['rows'],ar['matrix']['columns'],ar['rank'],tr['rank'],file=sys.stderr)
    print(json.dumps(out))
calc()
