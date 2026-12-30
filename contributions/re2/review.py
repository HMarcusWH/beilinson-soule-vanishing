"""Replay retained exact matrices and finite RE2 results. Run with --lean to
also recompile the two composed proofs. No source ZIP or producer is needed."""
import json,sys,os
from pathlib import Path
if not __debug__:raise RuntimeError('Run without -O')
os.environ.update(ENCABULATOR_NATIVE='',ENCABULATOR_LINEAR='')
from encabulator_mcp import linear as L, shtuka as a
p=Path(sys.argv[sys.argv.index('--results')+1]) if '--results' in sys.argv else Path(__file__).parent/'results'
def load(s):return json.loads((p/(s+'.json')).read_text())
count=0
def check(m,c,b=None):
    global count
    r=L.linear_check(matrix=m,certificate=c,**({} if b is None else {'rhs':b}))
    assert r['verified']
    count+=1
    return r['replay']
for name,v in load('pentads')['cases'].items():
    r={k:check(w['matrix'],w['certificate'])['rank'] for k,w in v['proofs'].items()}
    assert (r['rho'],r['r'],r['rho_r'],r['theta'],r['r_theta'])==(v['rho'],v['r'],v['stack'],v['theta'],v['r_theta'])
    assert v['switches']-r['rho_r']==v['joint'] and r['theta']-r['r_theta']==v['covered']
    assert v['joint']-v['covered']==int(name=='omit_two')
for case in load('relative').values():
    for m in case.values():
        assert check(m['matrix'],m['certificate'])['rank']==m['rank']
    assert case['rows']['rank']+case['moves']['rank']==case['rows']['matrix']['columns']
web=load('web')
for j in web['jets']:assert check(j['matrix'],j['proof'])['rank']==j['rank']
for j in web['lift']:check(j['matrix'],j['answer']['certificate'],j['rhs'])
cube=load('cube')
for i,c in enumerate(cube['cases']):
    assert check(c['matrix'],c['rank']['certificate'])['rank']==480-i
    check(c['matrix'],c['solve']['certificate'],cube['rhs'])
bridge=load("bridge")
for i,r in enumerate(bridge["cases"]):
    assert check(r["matrix"],r["rank"]["certificate"])["rank"]==5-i
    check(r["matrix"],r["solve"]["certificate"],bridge["rhs"])
assert count==56
print('linear certificates checked',count,flush=True)
finite=joined=0
for r in load('pages'):
    d=r['data'];ev=r['evidence']
    assert a.shtuka('check','integral_pages',d,ev)['verified']
    assert ev['result']['summary']['integral_member']==(abs(r['n'])==1)
    finite+=1
    for page in [r['e'],r['e']+1]:
        k='transport'+str(page)
        if k in r:
            assert a.shtuka('check','transport_page',dict(d,page=page),r[k])['verified']
            finite+=1
    if 'composed' in r and '--lean' in sys.argv:
        x=r['composed']
        q=a.shtuka('review','integral_pages',d,x['evidence'])
        assert q['verified'] and q['conclusion']==x['conclusion'] and q['conclusion']['premises_met']
        joined+=1
assert finite==32 and joined==(2 if '--lean' in sys.argv else 0)
print('checked finite receipts',finite,'recompiled joins',joined)
