"""Integrity check and clean read-only replay. Standard library unless --full."""
from pathlib import Path
import sys,hashlib,subprocess
if not __debug__:raise RuntimeError('Assertions required')
base=Path(__file__).resolve().parent
for row in (base/'SHA256SUMS').read_text().splitlines():
    sha,name=row.split('  ',1)
    assert hashlib.sha256((base/name).read_bytes()).hexdigest()==sha,name
assert {p.name for p in base.glob('q*.json')}=={f'q{p}.json'for p in (5,7,11,13,17,19,23,29,31)}
def run(script,reference):
    result=subprocess.run([sys.executable,'-B','-u',script],cwd=base,check=True,stdout=subprocess.PIPE,text=True)
    print(result.stdout,end='',flush=True)
    assert result.stdout==(base/reference).read_text(),script
run('quotient.py','quot.log')
run('chart.py','chart.log')
if '--full' in sys.argv:run('replay.py','replay.log')
print('PASS checksums and replay')
