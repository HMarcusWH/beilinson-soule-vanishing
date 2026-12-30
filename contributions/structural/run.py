"""Run all replays in a private temporary directory and compare generated witnesses."""
from pathlib import Path
import tempfile,subprocess,sys,shutil,hashlib
home=Path(__file__).resolve().parent
def check(a,b):
    if a.read_bytes()!=b.read_bytes():raise RuntimeError('output mismatch for '+a.name)
with tempfile.TemporaryDirectory() as work:
    w=Path(work)
    for p in home.glob('*.py'):shutil.copyfile(p,w/p.name)
    for name in ('paired','residual','obstructions','allframes','verify_frames','escape','replay','solve','projectors'):
        cmd=[sys.executable,name+'.py']
        if name in ['paired','residual','allframes']:cmd+=['--csv']
        proc=subprocess.run(cmd,cwd=w,capture_output=True)
        if proc.returncode:
            print(proc.stdout.decode(),proc.stderr.decode())
            raise RuntimeError(name)
        (w/(name+'.txt')).write_bytes(proc.stdout)
        check(home/(name+'.txt'),w/(name+'.txt'))
        print('PASS ',name,flush=True)
    for name in ['paired-endpoints.csv','paired-residual.csv','affine-pivots.csv','frame-pivots.csv']:
        check(home/name,w/name)
        print('MATCH',name,flush=True)
print('All computational checks reproduced. See check_sources.py for the separate donor check.')
