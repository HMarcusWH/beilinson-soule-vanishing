"""Recompute the complete replay in a fresh directory. Optional --core skips SymPy."""
from pathlib import Path
import tempfile,shutil,hashlib,sys,subprocess,os
root=Path(__file__).resolve().parent
if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):raise RuntimeError('Assertions must be enabled')
def check_hashes():
    for line in (root/'SHA256SUMS').read_text().splitlines():
        h,f=line.split('  ',1)
        assert hashlib.sha256((root/f).read_bytes()).hexdigest()==h,f
    print('PASS  archive file digests',flush=True)
def main():
    if (root/'SHA256SUMS').exists():check_hashes()
    with tempfile.TemporaryDirectory() as work:
        d=Path(work)
        for file in list(root.glob('*.py'))+[root/'paired-endpoints.csv',root/'expand.cpp']:
            shutil.copy(file,d)
        def run(*cmd):return subprocess.check_output(cmd,cwd=d,text=True)
        def compare(output,name):
            assert output==(root/(name+'.txt')).read_text(),(name,output)
            print(output,end='',flush=True)
        for name in ['verify','obstruction','gluing','split','frames','face_probe']+([] if '--core' in sys.argv else ['decode']):
            compare(run(sys.executable,name+'.py'),name)
        for f in ('points.tsv','frames.tsv'):assert (root/f).read_text()==(d/f).read_text()
        print('PASS  regenerated both tables',flush=True)
        run(os.getenv('CXX','g++'),'-O3','-std=c++20','expand.cpp','-o','expand')
        compare(run('./expand'),'expand')
        # Perturb one of the 720 weights uniformly on its entire 16-box group.
        # All local toggle and endpoint coefficient tests still hold.
        f=d/'frames.tsv'
        v=f.read_text().splitlines()
        for i in range(1,17):
            t=v[i].split('\t');t[3]=str(int(t[3])+1);v[i]='\t'.join(t)
        f.write_text('\n'.join(v)+'\n')
        p=subprocess.run(['./expand'],cwd=d,capture_output=True,text=True)
        assert p.returncode and 'nonzero inactive residue' in p.stderr,p
        print('PASS  one altered group weight rejected at the inactive residue check')
if __name__=='__main__':main()
