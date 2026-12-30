"""Random access to the 56 solution words, in chronological order.
Normal mode prints lengths as bit counts. Position and word numbers are zero based.
"""
from functools import cache
from bisect import bisect_right
from fractions import Fraction as Q
from math import lcm
from argparse import ArgumentParser
from pathlib import Path
import json,sys
if not __debug__:raise RuntimeError("Run with assertions enabled")
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(60000)
def load(p):return json.loads(Path(p+'.json').read_bytes())

class Text:
    """Lazy word with lengths in original letters. Products use matrix order."""
    __slots__=('n','read')
    def __init__(self,n,read):
        self.n=n;self.read=read
    def __getitem__(self,i):
        if not 0<=i<self.n:raise IndexError(i)
        return self.read(i)
    def signed(self,k):
        if k<0:return Text(-k*self.n,lambda i:-self[self.n-1-i%self.n])
        if k==1:return self
        return Text(k*self.n,lambda i:self[i%self.n])
    def __neg__(self):return self.signed(-1)
def join(seq):
    seq=[a for a in seq if a.n]
    if len(seq)==1:return seq[0]
    ends=[0]
    for a in seq:ends.append(ends[-1]+a.n)
    def at(i):
        j=bisect_right(ends,i)-1
        return seq[j][i-ends[j]]
    return Text(ends[-1],at)
def raw(seq):
    seq=tuple(seq)
    return Text(len(seq),seq.__getitem__)

class Run:
    """A positive word in involutions. The weight of a letter is its old length.
    stat[j] stores count and sum of old prefix lengths at occurrences of j."""
    __slots__=('text','stat','locate')
    def __init__(self,text,stat,locate):
        self.text=text;self.stat=stat;self.locate=locate
    def span(self,j,offset,r):
        a,b=self.stat.get(j,(0,0))
        return a*(r+2*offset)+2*b
def symbol(j,word):
    return Run(word,{j:(1,0)},lambda j,p,r,i:(p,i))
def cat(seq):
    seq=list(seq)
    if len(seq)==1:return seq[0]
    stat={};length=0
    for v in seq:
        for j,(n,p) in v.stat.items():
            a,b=stat.get(j,(0,0));stat[j]=(a+n,b+p+n*length)
        length+=v.text.n
    def locate(j,p,r,i):
        for v in seq:
            span=v.span(j,p,r)
            if i<span:return v.locate(j,p,r,i)
            p+=v.text.n;i-=span
        raise IndexError(i)
    return Run(join(t.text for t in seq),stat,locate)
def repeated(v,t):
    assert t>=0
    length=v.text.n
    stat={j:(a*t,b*t+a*length*(t*(t-1)//2)) for j,(a,b) in v.stat.items()}
    def locate(j,p,r,i):
        n,b=v.stat[j]
        def span(k):return k*(n*(r+2*p)+2*b+n*length*(k-1))
        # Greatest k with span(k)<=i, by the integer quadratic formula.
        from math import isqrt
        A=n*length;B=n*(r+2*p)+2*b-A
        k=(isqrt(B*B+4*A*i)-B)//(2*A)
        assert 0<=k<t and span(k)<=i<span(k+1)
        return v.locate(j,p+k*length,r,i-span(k))
    return Run(v.text.signed(t),stat,locate)
def orbit_word(v,r,j):
    # For each occurrence of j with prefix p, emit p^-1 r p.
    def at(i):
        a,k=v.locate(j,0,r.n,i)
        if k<a:return -v.text[a-1-k]
        if k<a+r.n:return r[k-a]
        return v.text[k-a-r.n]
    return Text(v.span(j,0,r.n),at)
class Packet:
    def __init__(self,p=None,c=None,e=None):
        if p is None:p=load("programs")
        if c is None:c=load("changes")
        if e is None:e=load("solution")['words']
        self.c=c;self.p=p
        self.extra=[raw(reversed(w)) for w in e[:-1]]
        self.order=p['order']
        old=[]
        for op,*v in p['old']:
            if op=='g':z=raw(v)
            elif op=='m':z=join(old[j] for j in v)
            elif op=='i':z=-old[v[0]]
            else:
                assert op=='p'
                z=old[v[0]].signed(v[1])
            old.append(z)
        self.h=[old[i] for i in p['conjugators']]
        self.K=[raw(reversed(e[j][:2])) for j in self.order]
        self.k=[symbol(i,join([-h,x,h])) for i,(h,x) in enumerate(zip(self.h,self.K))]
        @cache
        def program(i,back=False):
            op,*v=p['new'][i]
            if op=='g':return self.k[v[0]-1]
            if op=='i':return program(v[0],not back)
            if op=='m':return cat(program(t,back) for t in (reversed(v) if back else v))
            assert op=='p' and v[1]>=0
            return repeated(program(v[0],back),v[1])
        def spelling(i):return program(p['spelling'][abs(i)-1],i<0)
        def x(i):
            tag,*a=c['names'][i-1]
            return raw(a) if tag=='s' else spelling(i).text
        def y(i):
            return x(i) if i>0 else -x(-i)
        self.cycles=[join(y(i) for i in w) for w in c['cycles']]
        self.shifts=[cat(spelling(i) for i in w) for w in c['shifts']]
        self.n=lcm(*(Q(m).denominator for _,_,m in c['terms']))
        self.terms=[(a,b,-int(Q(m)*self.n)) for a,b,m in c['terms']]
        self.cumulative={}
    def totals(self,i):
        if i not in self.cumulative:
            totals=[0]
            for a,b,m in self.terms:
                totals.append(totals[-1]+self.shifts[b].span(i,0,self.cycles[a].n*abs(m)))
            self.cumulative[i]=totals
        return self.cumulative[i]
    def gamma(self,i):
        totals=self.totals(i)
        def at(j):
            t=bisect_right(totals,j)-1
            a,b,m=self.terms[t]
            return orbit_word(self.shifts[b],self.cycles[a].signed(m),i)[j-totals[t]]
        return Text(totals[-1],at)
    def word(self,j):
        if not 0<=j<56:raise IndexError(j)
        b=self.extra[j]
        if j in self.order:
            i=self.order.index(j);h=self.h[i];k=self.K[i]
            p=join([h,self.gamma(i),-h])
            b=join([b.signed(2*self.n),p,-k,-p,k])
        return Text(b.n,lambda i:b[b.n-i-1])

def test_packet():
    # Build two short substitutions by hand and compare every letter.
    # This tests the spelling conventions, not a PGL2 fixture.
    e=[[1,-2,1,-2],[3,-4,3,-4]]+[[3,-3]]*54+[[5,-5]]
    p=dict(order=[0,1],old=[['g',5],['g',6],['i',1],['m',0,2],['p',1,2]],
           conjugators=[3,4],new=[['g',1],['g',2],['m',0,1,1],['i',2],['p',3,2]],
           spelling=[4,2])
    c=dict(names=[['s',7],['n']],cycles=[[1,-2,1],[2,1]],shifts=[[-2,1],[-1]],
           terms=[[0,0,'1/3'],[1,1,'-2/3']])
    L=Packet(p,c,e)
    def rev(w):return [-a for a in w[::-1]]
    h=[[5,-6],[6,6]]
    B=[a[::-1] for a in e[:2]]
    K=[a[:2] for a in B]
    k=[rev(v)+x+v for v,x in zip(h,K)]
    r=[[7]+rev(k[0]+k[1]*2)+[7],k[0]+k[1]*2+[7]]
    shifts=[[1,1,0]*3,[0,1,1]*2]
    for j in (0,1):
        gamma=[]
        for v,y in zip(shifts,[rev(r[0]),r[1]*2]):
            prefix=[]
            for a in v:
                if a==j:gamma+=rev(prefix)+y+prefix
                prefix+=k[a]
        assert list(L.gamma(j))==gamma
        z=h[j]+gamma+rev(h[j])
        w=B[j]*6+z+rev(K[j])+rev(z)+K[j]
        assert list(L.word(j))==w[::-1]
    assert all(list(L.word(j))==e[j] for j in range(2,56))
    print("verified two substitutions, every letter, against a hand expansion")

def test_small():
    aa=raw([1,-3,1]);bb=raw([-4,1,2,3,7]);cc=raw([9,-2])
    s=symbol(0,aa);t=symbol(1,bb)
    v=cat([s,repeated(cat([s,t,t]),7),t,repeated(cat([t,t,s]),3)])
    indices=[0]+[0,1,1]*7+[1]+[1,1,0]*3
    for j in (0,1):
        for r in [cc,cc.signed(-3),raw([])]:
            p=[];z=[]
            for e in indices:
                if e==j:z.extend([-i for i in reversed(p)]+list(r)+p)
                p+=list((aa,bb)[e])
            assert list(orbit_word(v,r,j))==z
    print("verified small decoder against full expansion")
if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('--word',type=int)
    ap.add_argument('--start',type=int,default=0,help='negative values count from the end')
    ap.add_argument('--count',type=int,default=16)
    ap.add_argument('--length',action='store_true')
    a=ap.parse_args();sys.setrecursionlimit(10000)
    if a.word is not None:
        w=Packet().word(a.word)
        if a.length:print(w.n)
        else:
            offset=a.start if a.start>=0 else w.n+a.start
            assert 0<=offset<=w.n and a.count>=0
            print(' '.join(str(w[i]) for i in range(offset,min(offset+a.count,w.n))))
    else:
        test_small()
        test_packet()
        packets=Packet()
        for j in range(56):
            w=packets.word(j)
            for i in [0,w.n//7,w.n//3,w.n//2,w.n*5//7,w.n-1]:
                assert 1<=abs(w[i])<=480
            if j in packets.order:print(j,'length bit count',w.n.bit_length(),'decimal digits',len(str(w.n)))
        print('PASS 56 words')
