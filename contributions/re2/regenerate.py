"""Reproduce the computations in a fresh directory, leaving saved results alone.
Usage: python -IB regenerate.py UPLOAD_DIR DESTINATION
UPLOAD_DIR must have the two original source ZIPs under their supplied names.
"""
import os,json,hashlib,subprocess,sys,zipfile,tempfile,shutil
from pathlib import Path
if not __debug__:raise RuntimeError('Run without -O')
home=Path(__file__).resolve().parent
src=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve()
if out.exists():raise FileExistsError('Choose a new results directory')
expected={s[66:]:s[:64] for s in (home/'results/inputs.sha256').read_text().splitlines()}
z=src/'Research-source-and-certificates(6).zip';l=src/'Lean-incidence(6).zip'
for p in (z,l):
    with p.open('rb') as f:assert hashlib.file_digest(f,'sha256').hexdigest()==expected[p.name]
re2=Path(os.environ['RE2_ROOT']).resolve()
assert subprocess.check_output(['git','-C',str(re2),'rev-parse','HEAD^{tree}'],text=True).strip()=='a1d55d5d9df6c1ec203ea6ba86372a99016f2878'
for key in ('ENCABULATOR_NATIVE','SOLVER','ENCABULATOR_LEAN'):
    if not Path(os.environ[key]).is_file():raise RuntimeError('Set '+key+' to an absolute executable path')
out.mkdir(parents=True)
def go(destination,*args):
    print(destination,flush=True)
    with (out/destination).open('wb') as sink:
        subprocess.run(args,cwd=home,stdout=sink,check=True)
def py(destination,name,*args):go(destination,sys.executable,'-IB',home/name,*args)
py('archive.json','check_archive.py',z,l)
with tempfile.TemporaryDirectory() as d:
    code=Path(d)/'source'
    with zipfile.ZipFile(z) as archive:
        for name in archive.namelist():
            if name.startswith('source/roadmap/') and name.endswith(('.py','.json')):
                dst=Path(d)/name
                assert dst.resolve().is_relative_to(code)
                dst.parent.mkdir(exist_ok=True,parents=True)
                with archive.open(name) as a,dst.open('wb') as b:shutil.copyfileobj(a,b)
    rd=code/'roadmap'
    py('reflect.txt',rd/'reflection.py','--engine',re2)
    py('mixed.txt',rd/'mixed_lifts.py','--engine',re2,'--replay',rd/'mixed-lifts-witness.json')
    py('pentads.json','pentads.py',code)
py('relative.json','relative.py',out/'pentads.json')
for short,script in [('anchor','anchor'),('seam','seam'),('cube','cube_solve'),('descent','descent'),
                     ('bridge','bridge'),('web','web'),('pages','pages')]:
    py(short+'.json',script+'.py')
go('lean.txt',os.environ['ENCABULATOR_LEAN'],'Reduction.lean')
# Review the new outputs, not the bundled receipts.
py('review.txt','review.py','--lean','--results',out)
print('All replays finished.')
