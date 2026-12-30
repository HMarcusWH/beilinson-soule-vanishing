"""Reproduce the two examples in a clean, temporary workspace."""
import sys,tempfile,hashlib,subprocess,shutil
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
base=Path(__file__).resolve().parent
def run(path,s):
    print(path.name,s,flush=True)
    subprocess.run([sys.executable,'-E','-s','-B','-u',s],cwd=path,check=True)
def compare(a,b):
    assert a.read_bytes()==b.read_bytes(),str(a)
    print('MATCH',a.name,hashlib.sha256(a.read_bytes()).hexdigest(),flush=True)
def main(w):
    for line in (base/'SHA256SUMS').read_text().splitlines():
        h,f=line.split('  ',1)
        assert hashlib.sha256((base/f).read_bytes()).hexdigest()==h,f
    for sub in ['.','rational']:
        src=base/sub;out=w/sub
        out.mkdir(exist_ok=True)
        for f in ['basis_make.py','raw.py','cubes.py','actual.py','whole.py','compress.py']:
            shutil.copyfile(src/f,out/f)
        if '--rebuild' in sys.argv:
            run(out,'basis_make.py')
            compare(out/'basis.json',src/'basis.json')
            run(out,'actual.py')
            compare(out/'fox.json',src/'fox.json')
            run(out,'compress.py')
            compare(out/'square.json',src/'square.json')
        else:
            for f in ['basis.json','fox.json','square.json']:shutil.copyfile(src/f,out/f)
        run(out,'whole.py')
    shutil.copyfile(base/'direct.py',w/'direct.py')
    run(w,'direct.py')
    shutil.copyfile(base/'solve.py',w/'solve.py')
    for test,name in [('functions','solved-function.json'),('gaussian','solved-gaussian.json')]:
        with (w/name).open('wb') as f:
            subprocess.run([sys.executable,'-E','-s','-B','solve.py',test],cwd=w,stdout=f,check=True)
        compare(w/name,base/name)
    print('PASS all four Fox certificates and both exact cycle solves')
if __name__=='__main__':
    with tempfile.TemporaryDirectory()as temp:main(Path(temp))
