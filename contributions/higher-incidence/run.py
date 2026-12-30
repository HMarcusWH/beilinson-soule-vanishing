"""Clean-room replay. The positive construction runs before testing any output."""
import subprocess,sys,hashlib,shutil,tempfile,os
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
base=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
manifest=base/'SHA256SUMS'
if manifest.exists():
    rows=manifest.read_text().splitlines()
    for r in rows:
        digest,f=r.split('  ')
        assert sha(base/f)==digest,f
    print('PASS manifest',len(rows),'files',flush=True)
with tempfile.TemporaryDirectory()as name:
    work=Path(name)
    def copy(f):shutil.copyfile(base/f,work/f)
    def run(f):
        print('Running',f,flush=True)
        subprocess.run([sys.executable,'-E','-s','-B','-u',f],cwd=work,check=True)
    for f in ['solve.py','stress.py','files.py','loop.py','relators.py','gluing.py','pentads.csv']:copy(f)
    print('Initial files',sorted(p.name for p in work.iterdir()),flush=True)
    run('solve.py')
    assert sha(work/'solution.json')==sha(base/'solution.json')
    print('PASS identical correction',sha(work/'solution.json'),flush=True)
    for f in ['obstruction.py','check_rank.py','verify.py','all_choices.py','variants.py']:copy(f)
    run('obstruction.py')
    assert sha(work/'minor.csv')==sha(base/'minor.csv')
    run('check_rank.py')
    run('all_choices.py')
    run('verify.py')
    if '--variants' in sys.argv:run('variants.py')
print('PASS replay')
