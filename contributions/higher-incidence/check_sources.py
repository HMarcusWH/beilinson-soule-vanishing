"""Optional check against local Git snapshots. No network access required."""
import csv, subprocess, hashlib, sys
from pathlib import Path
if not __debug__: raise RuntimeError("Run without -O")
if len(sys.argv)!=2: raise SystemExit("usage: python check_sources.py PARENT_OF_THREE_GIT_TREES")
root=Path(sys.argv[1])
with open("sources.csv") as f: rows=list(csv.DictReader(f))
for row in rows:
    d=root/row["repository"].split("/")[-1]
    ref=row['commit']+':'+row['path']
    def git(*args):return subprocess.check_output(['git','-C',str(d),*args])
    assert git('rev-parse',ref).decode().strip()==row['blob']
    entire=git('show',ref)
    part=b''.join(entire.splitlines(keepends=True)[int(row['first'])-1:int(row['last'])])
    assert hashlib.sha256(part).hexdigest()==row['sha256']
print("PASS ",len(rows),"pinned ranges,",len({(r['repository'],r['path']) for r in rows}),"paths,",len({r['blob'] for r in rows}),"distinct Git blobs")
