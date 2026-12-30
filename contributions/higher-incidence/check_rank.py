"""A second rank lower bound from dense elimination over F_1009."""
import csv
if not __debug__:raise RuntimeError('Assertions required')
def dense(rows,p=1009):
    a=[[n%p for n in r]for r in rows]
    m=len(a); n=len(a[0]);i=0
    for j in range(n):
        k=next((k for k in range(i,m) if a[k][j]),None)
        if k is None:continue
        a[i],a[k]=a[k],a[i]
        t=pow(a[i][j],-1,p)
        for k in range(i+1,m):
            if a[k][j]:
                c=a[k][j]*t%p
                a[k]=[(x-c*y)%p for x,y in zip(a[k],a[i])]
        i+=1
    return i
with open('minor.csv')as f:
    c=csv.reader(f)
    labels=next(c)[1:];rows=[list(map(int,r[1:]))for r in c]
assert len(set(labels))==93 and len(rows)==97
assert dense(rows[:-1])==92 and dense(rows)==93
print('PASS independent modular lower bounds 92 and 93')
