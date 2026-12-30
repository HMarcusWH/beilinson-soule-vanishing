"""Re-read the ranges from the original three Git objects. Arguments name the three repositories' parent directory."""
import sys,subprocess,hashlib,csv,io
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
path=Path(__file__).with_name('donors.csv')
base=Path(sys.argv[1]).resolve()
for r in csv.DictReader(path.open()):
    d=base/r['repository'].split('/')[-1]
    raw=subprocess.check_output(['git','-C',str(d),'show',r['revision']+':'+r['file']])
    assert hashlib.sha256(raw).hexdigest()==r['file_sha256']
    lines=raw.splitlines(keepends=True)
    lo,hi=int(r['first']),int(r['last'])
    assert 1<=lo<=hi<=len(lines)
    data=b''.join(lines[lo-1:hi])
    assert hashlib.sha256(data).hexdigest()==r['range_sha256']
    print(r['id'],Path(r['file']).name,'PASS')
