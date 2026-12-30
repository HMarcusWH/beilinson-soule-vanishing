"""Verify the exact source packet after extraction, without a Lean rebuild."""
from pathlib import Path
from argparse import ArgumentParser
import re,hashlib,zipfile,tempfile,subprocess,sys
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def git(r,*args):return subprocess.check_output(['git','-C',str(r),*args],text=True).strip()
def audit(root):
    named=re.findall(r'^#print axioms (\S+)',(root/'lean/LoopAudit.lean').read_text(),re.M)
    raw=[]
    for f in (root/'lean/Research').glob('*.lean'):
        text=f.read_text()
        ns,=re.findall(r'^namespace (\S+)',text,re.M)
        raw+=[ns+'.'+n for n in re.findall(r'^theorem (\S+)',text,re.M)]
        assert not re.search(r'\b(sorry|admit|axiom)\b',text)
    export=[n.split('.{')[0] for n in re.findall(r'^theorem (\S+)',(root/'statements.txt').read_text(),re.M)]
    logged=re.findall(r"^'([^']+)' depends on axioms: \[(.*?)\]",(root/'lean.log').read_text(),re.M)
    assert len(set(named))==90 and all(sorted(z)==sorted(named) for z in [raw,export,[s for s,a in logged]])
    assert all(set(map(str.strip,a.split(',')))<={'propext','Classical.choice','Quot.sound'}for s,a in logged)
    print('PASS 90 names across Lean sources, audit target, statement listing and axiom log. Static check only.')
def main():
    parser=ArgumentParser()
    parser.add_argument('packet',type=Path)
    parser.add_argument('--donors',type=Path)
    parser.add_argument('--engine',type=Path)
    parser.add_argument('--boundary',action='store_true')
    a=parser.parse_args()
    root=a.packet.resolve()
    def run(here,*args):
        p=subprocess.run([sys.executable,'-X','utf8','-IB',*args],cwd=here,check=True,stdout=subprocess.PIPE,text=True)
        print(p.stdout.strip(),flush=True)
        return p.stdout
    assert sha(root/'main.pdf')=='f87a92e7dfd94931b08337cc714e774c4c993bfcc3d64a269f58a5c1dd9d71f4'
    run(root,'verify_files.py')
    audit(root)
    if a.donors:
        run(root,'verify_sources.py',*[a.donors.resolve()/repo for repo in ['zeta-23-lean','math','gln']])
    if a.engine:
        assert git(a.engine,'rev-parse','HEAD')=='9f10857a158088fe0bf6ec92f1fdf58dbdb9749c'
        r=run(root,'gluing.py','--engine',a.engine.resolve(),'--out','proofs','--replay')
        assert r.strip()==(root/'proofs-review.log').read_text().strip()
    if a.boundary:
        with tempfile.TemporaryDirectory()as name:
            folder=Path(name)
            with zipfile.ZipFile(root/'companion/Boundary-certificate.zip')as f:f.extractall(folder)
            pairs=[r.split('  ',1)for r in (folder/'SHA256SUMS').read_text().splitlines()]
            assert len(pairs)==15 and all(sha(folder/f)==h for h,f in pairs)
            print('PASS 15 companion digests')
            for script in ('verify','repair','negative','decode'):
                run(folder,script+'.py')
if __name__=='__main__':main()
