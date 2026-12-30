"""Reproduce the two constructions, starting with the signed pentads.
All dynamic files are created in a fresh temporary directory.
"""
from pathlib import Path
import tempfile,hashlib,subprocess,sys,shutil
if not __debug__:raise RuntimeError('Assertions required')
root=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x.read_bytes()).hexdigest()
def compare(x,y):
    assert x.read_bytes()==y.read_bytes(),(x,y)
    print('MATCH',y.name,sha(y),flush=True)
def run(w,script,*args):
    print('RUN',script.name,*[str(x) for x in args if isinstance(x,str)],flush=True)
    subprocess.run([sys.executable,'-E','-s','-u','-B',str(script),*map(str,args)],cwd=w,check=True)
def replay(top):
    d=top/'derive';d.mkdir()
    for f in ('loop.py','stress.py','files.py','relators.py','gluing.py','solve.py'):
        shutil.copyfile(root/'derive'/f,d/f)
    src=root/'input';chk=root/'checks';v=root/'variants'
    shutil.copyfile(src/'pentads.csv',d/'pentads.csv')
    print('Initial extraction workspace',sorted(f.name for f in d.iterdir()),flush=True)
    shutil.copyfile(root/'derive'/'row.py',d/'row.py')
    run(d,d/'row.py')
    compare(d/'row.json',src/'solution.json')
    (d/'row.json').unlink()
    (d/'row.py').unlink()
    run(d,d/'solve.py')
    shutil.copyfile(root/'derive'/'cyclic.py',d/'cyclic.py')
    run(d,d/'cyclic.py')
    compare(d/'solution.json',src/'solution.json')
    for f in ('obstruction.py','check_rank.py','verify.py'):shutil.copyfile(root/'derive'/f,d/f)
    for f in ('obstruction.py','check_rank.py','verify.py'):run(d,d/f)
    w=top/'work';shutil.copytree(src,w)
    shutil.copyfile(d/'solution.json',w/'solution.json')
    run(w,w/'compare_input.py',d)
    if '--full' in sys.argv:
        run(w,w/'central.py')
        run(w,w/'programs.py')
    run(w,w/'controls.py')
    for mode in ('original','five','short'):
        print('VARIANT',mode,flush=True)
        a=top/mode;shutil.copytree(w,a)
        if mode!='original':
            (a/'programs.json').unlink()
            build=chk/('five.py' if mode=='five' else 'shorten.py')
            if '--full' in sys.argv:
                # The nine-bridge compiler also reads the original construction.
                run(w,build,a/'programs.json')
                compare(a/'programs.json',v/(mode+'.json'))
            else:shutil.copyfile(v/(mode+'.json'),a/'programs.json')
        if mode=='five':
            p=a/'check56.py';s=p.read_text()
            for old,new in (('==len(slots)==9 and all','==len(slots)==5 and all'),
                            ('==len(set(changed))==9','==len(set(changed))==5')):
                assert s.count(old)==1
                s=s.replace(old,new)
            p.write_text(s)
        (a/'correction56.json').unlink()
        run(a,a/'check56.py')
        compare(a/'correction56.json',v/'correction5.json' if mode=='five' else src/'correction56.json')
        run(a,a/'decode.py')
        run(a,chk/'extra.py',mode)
        compare(a/'results.json',v/(mode+'-results.json'))
if __name__=='__main__':
    for line in (root/'SHA256SUMS').read_text().splitlines():
        h,p=line.split('  ',1);assert sha(root/p)==h,p
    with tempfile.TemporaryDirectory() as name:replay(Path(name))
    print('PASS all variants')
