"""Verify the pinned GitHub references in the January source map.

With no checkouts, check the references against the recorded index.
With all four checkouts, read the exact Git blobs and hash the cited lines.
No checkout is modified. Line numbers are inclusive and bytes retain line endings.
"""

from argparse import ArgumentParser
import csv
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
MAP = ROOT / "ongoing" / "six-point" / "transport" / "Sources.md"
INDEX = ROOT / "checks" / "2027-01-01-transport" / "donors.tsv"
NAMES = {"HMarcusWH/math": "math", "constantterm/gln": "gln",
         "HMarcusWH/zeta-23-lean": "zeta", "HMarcusWH/Riemann-Encabulator-2": "re2"}
FIELDS = ["repository", "commit", "path", "lines", "git_blob", "sha256"]
PIN = re.compile(r"([^/]+/[^/]+)/(tree|blob)/([0-9a-f]{40})"
                 r"(?:/([^#\s]+))?(?:#L(\d+)-L(\d+))?")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def references():
    refs, trees = set(), set()
    for href in re.findall(r"\(https://github\.com/([^)\s]+)\)", MAP.read_text("utf-8")):
        m = PIN.fullmatch(href)
        require(m, f"Malformed pinned reference {href}")
        repo, kind, commit, path, first, last = m.groups()
        require(repo in NAMES, f"Unexpected donor {repo}")
        if kind == "tree":
            trees.add((repo, commit))
            require(path is None,
                f"Expected a pinned repository root {href}")
            continue
        require(path and not path.startswith("-"), f"Invalid Git path in {href}")
        if first:
            require(1 <= int(first) <= int(last), f"Inverted range {href}")
        refs.add((repo, commit, path, f"{first}-{last}" if first else "all"))
    require({x[0] for x in refs} == NAMES.keys(), "Missing repository in source map")
    require(trees <= {x[:2] for x in refs}, "Tree and file revisions differ")
    return sorted(refs)


def read_blobs(checkout, specs):
    request = "".join(f"{sha}:{path}\n" for sha, path in specs).encode("utf-8")
    run = subprocess.run(["git", "-C", str(checkout), "cat-file", "--batch"],
                         input=request, stdout=subprocess.PIPE, check=True,
                         env={**os.environ, "GIT_NO_LAZY_FETCH": "1"})
    out = run.stdout
    offset = 0
    data = {}
    for key in specs:
        end = out.index(b"\n", offset)
        header = out[offset:end].split()
        require(len(header) == 3 and header[1] == b"blob", f"Missing Git blob {key}")
        size = int(header[2])
        start, offset = end + 1, end + 2 + size
        raw = out[start:start+size]
        require(offset <= len(out) and out[offset-1] == 10, f"Incomplete Git blob {key}")
        data[key] = (header[0].decode("ascii"), raw)
    require(offset == len(out), "Unexpected Git response")
    return data


def passages(refs, checkouts):
    rows = []
    for repo in sorted(checkouts):
        specs = sorted({(sha, p) for name, sha, p, _ in refs if name == repo})
        data = read_blobs(checkouts[repo], specs)
        for name, sha, path, lines in refs:
            if name != repo:
                continue
            blob, raw = data[sha, path]
            if lines != "all":
                first, last = map(int, lines.split("-"))
                parts = raw.splitlines(keepends=True)
                require(last <= len(parts), f"{path} cites {lines}, has {len(parts)} lines")
                raw = b"".join(parts[first-1:last])
                require(raw.strip(), f"Empty passage in {path} at {lines}")
            rows.append([repo, sha, path, lines, blob, sha256(raw).hexdigest()])
    return rows


def main():
    parser = ArgumentParser(description=__doc__)
    for name in NAMES.values():
        parser.add_argument("--" + name, type=Path)
    parser.add_argument("--write", action="store_true", help="Regenerate index from all checkouts")
    args = parser.parse_args()
    refs = references()
    roots = {repo: getattr(args, key) for repo, key in NAMES.items() if getattr(args, key)}
    require(not roots or len(roots) == len(NAMES), "Supply all four checkouts")
    require(not args.write or roots, "--write requires local repositories")
    rows = passages(refs, roots) if roots else []
    if args.write:
        with INDEX.open("w", encoding="utf-8", newline="") as f:
            writer = csv.writer(f, delimiter="\t", lineterminator="\n")
            writer.writerows([FIELDS, *rows])
    with INDEX.open(encoding="utf-8", newline="") as f:
        header, *saved = csv.reader(f, delimiter="\t")
    require(header == FIELDS and [tuple(x[:4]) for x in saved] == refs, "Reference list mismatch")
    for row in saved:
        require(len(row) == len(FIELDS) and re.fullmatch("[0-9a-f]{40}", row[4])
                and re.fullmatch("[0-9a-f]{64}", row[5]), f"Invalid digest row {row[:4]}")
    if roots:
        require(rows == saved, "Git blobs or line digests differ from the index")
    print(len(refs), "unique references in", len({x[:3] for x in refs}), "files,",
          "Git objects and ranges verified" if roots else "reference index verified")


if __name__ == "__main__":
    main()
