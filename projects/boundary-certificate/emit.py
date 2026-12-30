"""Stream either full or split witness in exact rational-function instructions.
The checker reads the compressed certificate independently of these routines.
"""
import json,sys
from itertools import combinations,islice
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
from argparse import ArgumentParser
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import verify as v
import repair
if not __debug__:raise SystemExit("Run without -O.")
BR=(None,Q(0),Q(1))
ID=tuple(range(5))

@cache
def order(x):
    def score(i):
        a=v.normalize(v.omit(x,i))[0]
        return min(a,1-a,1/a,1-1/a,a/(a-1),1/(1-a))
    return tuple(sorted(ID,key=score))

def input_terms():
    for (_,_,kind),a,b,m in v.input_list():
        x=tuple(v.X[i] for i in a)
        h=order(x)
        u,w=v.normalize(x)
        if kind!='2':
            data=(BR+(u,w),BR+v.normalize(b))
            yield 'line',m,data,ID,False
            yield 'line',-m*v.sign(h),data,h,True
        else:
            assert v.normalize(b)==(w,u)
            data=(v.phi(w/u),v.phi((1-w)/(1-u)))
            yield 'swap',-m*v.sign(h),data,h,True
def body(path):
    for part,b,n,rows in v.raw(path):
        for a,w in rows:
            x=tuple(v.points[i] for i in a)
            h=order(x)
            yield 'line',Q(n*w*v.sign(h),v.SCALE),(x,b),h,True
def cuts():
    for i,j in combinations(range(1,6),2):
        a=(0,i,j)
        yield a+tuple(t for t in range(1,6) if t not in a)
def fix_terms():
    for data,m in repair.short_repair().items():
        for w,r in [("135246",1),("235146",-1),("145236",-1),("245136",1)]:
            yield ("repair",Q(m*r,10),data,ID,tuple(int(i)-1 for i in w))
def expand_terms(it,split):
    for kind,m,data,h,average in it:
        if split and average:
            for c in cuts():yield kind,Q(m,10),data,h,c
        else:yield kind,Q(m),data,h,tuple(range(6))
def instructions(split=False,path=v.HOME/"raw.dat.gz"):
    yield from expand_terms(input_terms(),split)
    if split:yield from fix_terms()
    yield from expand_terms(body(path),split)

def stringify(x):
    if isinstance(x,Q):return str(x)
    if isinstance(x,(tuple,list)):return [stringify(y) for y in x]
    return x
if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument('--split',action='store_true')
    p.add_argument('--source',choices=['all','input','raw','repair'],default='all')
    p.add_argument('--limit',type=int,default=5,help='zero emits all rows')
    a=p.parse_args()
    if a.source=='all':rows=instructions(a.split)
    elif a.source=='raw':rows=expand_terms(body(v.HOME/'raw.dat.gz'),a.split)
    elif a.source=='input':rows=expand_terms(input_terms(),a.split)
    else:rows=fix_terms()
    for row in islice(rows,a.limit or None):print(json.dumps(stringify(row),separators=(',',':')))
