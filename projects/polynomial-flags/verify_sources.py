from pathlib import Path
import csv, subprocess, hashlib, sys, urllib.parse
if not __debug__:
    raise SystemExit("Enable assertions")
if len(sys.argv)!=4:
    raise SystemExit("Pass local clones of zeta-23-lean, math, gln in that order")
repos=dict(zip(["HMarcusWH/zeta-23-lean","HMarcusWH/math","constantterm/gln"],sys.argv[1:]))
rows=list(csv.DictReader((Path(__file__).parent/"references.csv").open(encoding="utf-8")))
assert len(rows)==15
checked={}
for i,row in enumerate(rows,1):
    assert i==int(row["id"])
    repo,rev,mod=row["repository"],row["revision"],row["path"]
    key=(repo,rev,mod)
    if key not in checked:
        checked[key]=subprocess.check_output(["git","-C",repos[repo],"show",rev+":"+mod])
    data=checked[key]
    lo,hi=int(row["first"]),int(row["last"])
    assert hashlib.sha256(data).hexdigest()==row["file_sha256"]
    lines=data.decode("utf-8").splitlines()
    assert 1<=lo<=hi<=len(lines)
    assert hashlib.sha256("\n".join(lines[lo-1:hi]).encode("utf-8")).hexdigest()==row["lines_sha256"]
    url="https://github.com/"+repo+"/blob/"+rev+"/"+urllib.parse.quote(mod,safe="/")+f"#L{lo}-L{hi}"
    assert row["url"]==url
print(len(rows),"pinned ranges checked in",len(checked),"source files")
