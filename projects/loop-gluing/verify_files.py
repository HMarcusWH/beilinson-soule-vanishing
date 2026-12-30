from pathlib import Path
import hashlib
root=Path(__file__).resolve().parent
lines=(root/'SHA256SUMS').read_text(encoding="utf-8").splitlines()
for line in lines:
    sha,name=line.split("  ",1)
    if hashlib.sha256((root/name).read_bytes()).hexdigest()!=sha:
        raise SystemExit("File changed "+name)
print(len(lines),"file digests passed")
