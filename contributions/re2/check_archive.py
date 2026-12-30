"""Verify the two original manifests and replay the 56 + 7 archived RE2 goals."""
import os, json, zipfile, subprocess, sys, tempfile, hashlib
from pathlib import Path
from copy import deepcopy
from collections import Counter
if not __debug__:
    raise RuntimeError("Run without -O")
root=Path(os.environ["RE2_ROOT"]).resolve()
sys.path.insert(0,str(root/'verification'))
import check_solver as check

def read(z,n): return json.loads(z.read(n))
def digest(b):return hashlib.sha256(b).hexdigest()
def scan(z):
    rows=z.read('SHA256SUMS').decode().splitlines()
    assert len(set(z.namelist()))==len(rows)+1==len(z.filelist)
    assert {r[66:] for r in rows}==set(z.namelist())-{'SHA256SUMS'}
    for r in rows:assert digest(z.read(r[66:]))==r[:64]
    return len(rows)
def run(main,lean):
    with zipfile.ZipFile(main) as z, zipfile.ZipFile(lean) as l, tempfile.TemporaryDirectory() as t:
        n1,n2=scan(z),scan(l)
        assert z.read("source-tree.txt")==l.read("source-tree.txt")
        assert z.read("checks/theorems.tsv")==l.read("checks/theorems.tsv")
        for p in l.namelist():
            if p.endswith('.lean'):assert z.read('source/'+p)==l.read(p)
        records=[]
        for path in sorted(z.namelist()):
            if path.startswith(('checks/as-depth/','checks/as-coordinates/')) and path.endswith('.request.json'):
                r=read(z,path)
                goal=r['goal']
                ev=read(z,path.replace('.request.json','.evidence.json'))
                prior=check.check(goal,ev,max_work=10**7)[0]
                assert prior==r['objective']['conclusion']
                f=Path(t)/'request.json'
                f.write_bytes(z.read(path))
                reply=json.loads(subprocess.check_output([os.environ['SOLVER'],'solve','--request',f],timeout=120))
                assert reply['objective_met'] and check.check(goal,reply['evidence'],max_work=10**7)[0]==prior
                bad=deepcopy(reply['evidence'])
                if 'leaf' in bad:bad['leaf'][0]['certificate']['solution'][0][1]='1234567'
                elif goal['kind']=='flag.joint':bad['result']['proof']['quadrants'][-1][-1]+=1
                else:bad['result']['proof']['cells'][0][-1]+=1
                try:check.check(goal,bad,max_work=10**7)
                except ValueError:pass
                else:raise AssertionError(path)
                records.append(dict(path=path,kind=goal['kind'],verified=True,
                                    identical=check.raw(ev)==check.raw(reply['evidence']),tamper_rejected=True))
        assert len(records)==63
        return dict(manifests=[n1,n2],lean_sources=sum(p.endswith('.lean') for p in l.namelist()),
          exported_names=len(l.read('checks/theorems.tsv').splitlines())-1,counts=dict(Counter(x["kind"] for x in records)),
          exact=sum(x["identical"] for x in records),receipts=records)
if __name__=='__main__':
    print(json.dumps(run(*sys.argv[1:]),indent=2))
