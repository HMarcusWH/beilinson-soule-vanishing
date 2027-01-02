"""Verify the frozen research packages, then optionally replay selected calculations.

Run python -IB tools/check.py [--replay] [--enlargement] [--six-point] [--foundation] from any directory.
The default check needs Python 3.12 and no third-party packages.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
from urllib.parse import unquote


ROOT = Path(__file__).resolve().parents[1]


def require(test, message):
    if not test:
        raise SystemExit(message)


def local(parent, name):
    p = (parent/name).resolve()
    require(p.is_relative_to(ROOT), f"Invalid path {name}")
    require(p.is_file(), f"Missing file {p.relative_to(ROOT)}")
    return p


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def manifest():
    recorded = {}
    manifest_path = ROOT/"tools"/"snapshot.sha256"
    for line in manifest_path.read_text(encoding="utf-8").splitlines():
        key, name = line.split("  ", 1)
        require(name not in recorded, f"Duplicate manifest path {name}")
        src = local(ROOT, name)
        require(digest(src) == key, f"Modified snapshot file {name}")
        recorded[name] = key
    print(len(recorded), "snapshot files verified", flush=True)
    return recorded


def bundles(recorded):
    meta = json.loads((ROOT/"tools"/"bundles.json").read_bytes())
    all_files = 0
    for folder, info in sorted(meta.items()):
        prefix = folder + "/"
        keys = sorted((n[len(prefix):], key) for n, key in recorded.items()
                      if n.startswith(prefix))
        require(len(keys) == info["count"], f"Wrong file count for {folder}")
        fingerprint = "".join(f"{key}  {name}\n" for name, key in keys)
        data = hashlib.sha256(fingerprint.encode()).hexdigest()
        require(data == info["members"], f"Archive member mismatch in {folder}")
        all_files += len(keys)
    checks = Counter()
    for name in sorted(recorded):
        if not name.endswith("/SHA256SUMS"):
            continue
        file = ROOT/name
        checks["manifests"] += 1
        for line in file.read_text(encoding="utf-8-sig").splitlines():
            match = re.fullmatch(r"([0-9a-f]{64}) [ *](.+)", line)
            require(match, f"Unexpected format in {name}")
            key, entry = match.groups()
            path = local(file.parent, entry)
            require(recorded.get(path.relative_to(ROOT).as_posix()) == key,
                    f"Inner checksum mismatch in {name} for {entry}")
            checks["digests"] += 1
    print(len(meta), "archives with", all_files, "members verified")
    print(checks["manifests"], "inner manifests with", checks["digests"],
          "digest entries verified")


def check_january():
    catalogue = ROOT/"papers"/"january.csv"
    with catalogue.open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    seen = set()
    for row in rows:
        pdf = local(ROOT, row["paper"])
        tex = local(ROOT, row["tex"])
        guide = local(ROOT, row["guide"])
        require(pdf not in seen and pdf.with_suffix(".tex") == tex,
                f"Bad paper and source pair for {pdf.name}")
        require(guide == pdf.parent/"README.md", f"Wrong guide for {pdf.name}")
        require(digest(pdf) == row["pdf_sha256"] and digest(tex) == row["tex_sha256"],
                f"Manuscript digest mismatch for {pdf.name}")
        seen.add(pdf)
    require(len(seen) == 4, "Expected four January manuscripts")
    print(len(seen), "January manuscript and source pairs verified")


def check_reading_list():
    catalogue = ROOT/"papers"/"index.csv"
    with catalogue.open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    seen = set()
    for row in rows:
        pdf = local(ROOT, row["paper"])
        require(pdf.name not in seen, f"Duplicate {pdf.name}")
        seen.add(pdf.name)
        require(digest(pdf) == digest(local(ROOT, row["archive_pdf"])),
                f"Reading copy mismatch {pdf.name}")
        local(ROOT, row["tex"])
        local(ROOT, row["guide"])
    require(seen == {f.name for f in (ROOT/"papers").glob("*.pdf")},
            "The PDF catalogue and papers directory do not agree")
    print(len(seen), "reading copies match their sources")
    index = ROOT/"tools"/"lean-projects.csv"
    with index.open(encoding="utf-8", newline="") as f:
        lean = list(csv.DictReader(f))
    for row in lean:
        path = ROOT/row["directory"]
        local(path, "lean-toolchain")
        local(path, "lakefile.toml")
        local(ROOT, row["guide"])
        if row["entry"]:
            local(path, row["entry"])
    print(len(lean), "Lake project entries checked")
    for doc in [*ROOT.glob("*.md"), ROOT/"papers"/"README.md",
                ROOT/"contributions"/"README.md", ROOT/"projects"/"README.md",
                *sorted((ROOT/"ongoing").glob("*/*.md")),
                *sorted((ROOT/"ongoing"/"six-point"/"transport").rglob("*.md")),
                *sorted((ROOT/"checks").glob("*/README.md"))]:
        for href in re.findall(r"\[[^\]\n]*\]\(([^)\s]+)\)",
                               doc.read_text(encoding="utf-8")):
            if href.startswith(("http://", "https://", "#", "mailto:")):
                continue
            path = (doc.parent/unquote(href.split("#")[0])).resolve()
            require(path.is_relative_to(ROOT) and path.exists(),
                    f"Broken local link in {doc.relative_to(ROOT)} to {href}")
    print("Guide links verified", flush=True)


def run(folder, script, *args, isolated=False):
    mode = "-IB" if isolated else "-B"
    print(f"Running {folder}/{script}", *args, flush=True)
    subprocess.run([sys.executable, "-X", "utf8", mode, script, *args],
                   cwd=ROOT/folder, check=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true",
                        help="Also run the 56-word checks and rank-jump example")
    parser.add_argument("--enlargement", action="store_true",
                        help="Also check the two enlargements, seven words and nine one-prime cases")
    parser.add_argument("--six-point", action="store_true",
                        help="Check pentads, bar chains, word diagrams and the recorded Lean index")
    parser.add_argument("--foundation", action="store_true",
                        help="Also run the six foundation checks with pinned packages")
    options = parser.parse_args()
    require(sys.version_info >= (3, 11), "Use Python 3.12")
    require(__debug__, "Run without optimization")
    recorded = manifest()
    bundles(recorded)
    check_reading_list()
    check_january()
    if options.replay:
        root = "projects/fifty-six"
        run(root, "check56.py", isolated=True)
        run(root, "compare_input.py", "../../contributions/higher-incidence")
        run(root, "controls.py")
        run(root, "decode.py", isolated=True)
        run(root, "central.py")
        run(root, "programs.py")
        run("ongoing/binary-pencils", "examples.py", isolated=True)
    if options.enlargement:
        for folder, title in [("finite-enlargement", "BS-Finite-Enlargement"),
                              ("one-prime", "BS-One-Prime")]:
            source = ROOT/"contributions"
            filename = title+".pdf"
            require((source/filename).read_bytes().startswith((source/folder/filename).read_bytes()),
                    f"Archived PDF is not the prefix of {filename}")
            run("contributions/"+folder, "run.py", isolated=True)
        for script in ["derive.py", "verify_seven.py", "check_markings.py"]:
            run("ongoing/finite-enlargement", script, isolated=True)
        run("tools", "verify_hecke.py", isolated=True)
    if options.six_point:
        run("tools", "transport_index.py", isolated=True)
        run("tools", "transport_sources.py", isolated=True)
        for script in ["short/check.py", "pairs/check.py", "replay.py", "bar.py",
                       "transport/panels.py", "transport/control.py", "transport/newton.py",
                       "transport/interpolation.py", "transport/face_price.py",
                       "transport/spectra.py", "transport/trilogarithm/differential.py",
                       "transport/jets/contact.py", "transport/words/words.py"]:
            run("ongoing/six-point", script)
    if options.foundation:
        root = "foundation/source"
        for name in ["audit_claims", "test_workspace", "test_roadmap", "test_links"]:
            run(root, f"tests/{name}.py", isolated=True)
        run(root, "verify.py", "--enumerate")
        run(root, "tests/test_plan.py")
    if options.replay or options.foundation or options.enlargement or options.six_point:
        require(recorded == manifest(), "Snapshot changed during replay")
    print("PASS")


if __name__ == "__main__":
    main()
