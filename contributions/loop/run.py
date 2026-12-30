"""Clean-directory replay. Run without -O. Use --core to omit SymPy checks."""
from pathlib import Path
import tempfile,shutil,hashlib,sys,subprocess,os
root=Path(__file__).resolve().parent
if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):raise RuntimeError('Assertions must be enabled')
def main():
    if (root/'SHA256SUMS').exists():
        for line in (root/'SHA256SUMS').read_text().splitlines():
            h,f=line.split('  ',1)
            assert hashlib.sha256((root/f).read_bytes()).hexdigest()==h,f
        print('PASS  file digests',flush=True)
    with tempfile.TemporaryDirectory() as work:
        d=Path(work)
        for file in root.glob('*.py'):shutil.copy(file,d)
        def run(name):return subprocess.check_output([sys.executable,name+'.py'],cwd=d,text=True)
        def same(name):assert (root/name).read_bytes()==(d/name).read_bytes(),name
        run('fixture');same('pentads.csv')
        (d/'fixture.py').unlink()
        for name in ['solve','check','extend','universal','rectangles','endpoints']+([] if '--core' in sys.argv else ['stars','lift']):
            output=run(name)
            assert output==(root/(name+'.txt')).read_text(),(name,output)
            print(output,end='',flush=True)
            if name=='solve':
                same('filling.csv');same('moves.json')
        print('PASS  generated input, recovered solution and logs agree')
if __name__=='__main__':main()
