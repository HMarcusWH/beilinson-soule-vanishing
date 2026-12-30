"""Simple oriented chain format. All coefficients and coordinates are exact."""
import csv
from fractions import Fraction as Q
def save(path,C):
    with open(path,'w',newline='') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(['coefficient']+['x'+str(i) for i in range(len(next(iter(C))))])
        for t,m in C.items():w.writerow([m]+['inf' if x is None else x for x in t])
def read(path):
    C={}
    with open(path) as f:
        r=csv.reader(f)
        k=len(next(r))-1
        for row in r:
            assert len(row)==k+1
            t=tuple(None if x=='inf' else Q(x) for x in row[1:])
            assert t not in C and len(set(t))==k
            C[t]=Q(row[0]);assert C[t]
    return C
