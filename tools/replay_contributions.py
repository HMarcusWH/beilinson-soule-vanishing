"""Replay the two follow-up contributions, preserving original archive bytes.

From the repository root run python -IB tools/replay_contributions.py.
The default needs only Python 3.12. Add --full with NumPy 2.3.5 and
SymPy 1.14.0 to regenerate all three bridge constructions and the companion
boundary calculations. See REPRODUCING.md for optional external checks.
"""
from argparse import ArgumentParser
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
FIVE = ROOT/"contributions"/"five-bridges"
THREE = ROOT/"contributions"/"three-place"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def verify(folder):
    lines = (folder/"SHA256SUMS").read_text(encoding="utf-8").splitlines()
    for line in lines:
        digest, rel = line.split("  ", 1)
        file = (folder/rel).resolve()
        require(file.is_relative_to(folder) and file.is_file(), f"Missing {rel}")
        require(hashlib.sha256(file.read_bytes()).hexdigest() == digest,
                f"Bad digest for {rel}")
    print(folder.name, len(lines), "digests verified", flush=True)


def same(left, right):
    require(left.read_bytes() == right.read_bytes(), f"Mismatch {left} and {right}")


def run(folder, script, *args):
    subprocess.run([sys.executable, "-X", "utf8", "-B", script, *args],
                   check=True, cwd=folder)


def crosscheck():
    for folder in (THREE, FIVE):
        verify(folder)
        pdf, = folder.glob("*.pdf")
        require((ROOT/"papers"/pdf.name).read_bytes().startswith(pdf.read_bytes()),
                f"Archive PDF is not the base of {pdf.name}")
    original = ROOT/"projects"/"fifty-six"
    inputs = sorted(p for p in (FIVE/"input").iterdir() if p.is_file())
    require(len(inputs) == 15, "Expected 15 original inputs")
    for f in inputs:
        same(f, original/f.name)
    same(FIVE/"logs"/"references.csv", original/"references.csv")
    print("All 15 original bridge inputs and the source table match.", flush=True)


def quick_five(folder):
    # Reproduce the supplied cardinality change in an isolated copy.
    work = folder/"five"
    shutil.copytree(FIVE/"input", work)
    variant = FIVE/"variants"
    shutil.copyfile(variant/"five.json", work/"programs.json")
    script = work/"check56.py"
    source = script.read_text(encoding="utf-8")
    for before, after in (("==len(slots)==9 and all", "==len(slots)==5 and all"),
                          ("==len(set(changed))==9", "==len(set(changed))==5")):
        require(source.count(before) == 1, "Unexpected checker version")
        source = source.replace(before, after)
    script.write_text(source, encoding="utf-8")
    (work/"correction56.json").unlink()
    run(work, "check56.py")
    same(work/"correction56.json", variant/"correction5.json")
    run(work, "decode.py")
    # Run the existing corruption tests against this five-bridge program too.
    run(work, "controls.py")
    data = json.loads((variant/"five-results.json").read_bytes())
    require(data["order"] == [53, 11, 42, 47, 12], "Changed bridge indices")
    require(max(map(len, data["raw_lengths"])) == 57, "Wrong recorded length")
    print("PASS five-bridge correction matches byte for byte.", flush=True)


def full_five(folder):
    # The supplied driver does byte comparisons, including prettified JSON.
    # Windows would translate the one text-mode JSON writer to CRLF.
    if sys.platform != "win32":
        run(FIVE, "run.py", "--full")
        return
    local = folder/"source"
    shutil.copytree(FIVE, local)
    writer = local/"checks"/"extra.py"
    before = r"Path('results.json').write_text(json.dumps(data,indent=1)+'\n')"
    after = before[:-1] + r",newline='\n')"
    text = writer.read_text(encoding="utf-8")
    require(text.count(before) == 1, "Unexpected results writer")
    writer.write_text(text.replace(before, after), encoding="utf-8", newline="\n")
    # crosscheck() already verified every supplied file against its manifest.
    # Invoke the unmodified replay function with --full in sys.argv.
    require("--full" in sys.argv, "Full regeneration requires --full")
    runpy.run_path(str(local/"run.py"))["replay"](folder)
    print("PASS all variants", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--bridges-only", action="store_true")
    args = parser.parse_args()
    require(__debug__ and sys.flags.optimize == 0, "Enable Python assertions")
    crosscheck()
    if not args.bridges_only:
        for script in ("test_flux.py", "test_cube.py"):
            run(THREE, script)
        run(THREE, "check_packet.py", ROOT/"projects"/"loop-gluing",
            *(["--boundary"] if args.full else []))
    with tempfile.TemporaryDirectory() as name:
        (full_five if args.full else quick_five)(Path(name))
    print("PASS", flush=True)


if __name__ == "__main__":
    main()
