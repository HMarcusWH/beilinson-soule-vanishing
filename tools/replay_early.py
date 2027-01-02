"""Replay four early contributions in clean work directories on Windows or Unix.

Python 3.12 and SymPy 1.14.0 are required. Transfer also uses Lean 4.37.1
through Elan. Termination needs a C++20 compiler. See REPRODUCING.md.
"""
from argparse import ArgumentParser
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PACKETS = ("transfer", "structural", "termination", "loop")


def compare(source, name, actual):
    """Only platform text newlines may vary. CSV writers set their own endings."""
    expected = (source / name).read_bytes()
    if name.endswith((".txt", ".json", ".tsv")):
        actual = actual.replace(b"\r\n", b"\n")
    if actual != expected:
        raise SystemExit(f"{source.name}: mismatch in {name}")
    print(f"  matched {name}", flush=True)


def check_expansion(source, work, compiler):
    """Expand the faces independently. A changed frame weight must be detected."""
    executable = work / ("expand.exe" if os.name == "nt" else "expand")
    env = os.environ.copy()
    if os.name == "nt":
        # Portable Windows compilers keep the C++ runtime DLL beside the compiler.
        env["PATH"] = str(Path(compiler).parent) + os.pathsep + env.get("PATH", "")
    cmd = [compiler, "-O3", "-std=c++20", "expand.cpp", "-o", str(executable)]
    subprocess.run(cmd, check=True, cwd=work, env=env)
    compare(source, "expand.txt", subprocess.check_output([executable], cwd=work, env=env))

    frames = work / "frames.tsv"
    rows = frames.read_text(encoding="utf-8").splitlines()
    for i in range(1, 17):
        cols = rows[i].split("\t")
        cols[3] = str(int(cols[3]) + 1)
        rows[i] = "\t".join(cols)
    frames.write_text("\n".join(rows) + "\n", encoding="utf-8")
    result = subprocess.run([executable], cwd=work, env=env, capture_output=True)
    if result.returncode != 3 or b"nonzero inactive residue" not in result.stderr:
        raise SystemExit("Expected the inactive residue check to reject the changed weight")
    print("  rejected the altered group weight at the inactive residue check", flush=True)


def replay(packet, inputs, work, compiler):
    source = ROOT / "contributions" / packet
    for name in inputs:
        path = ROOT / name
        if path.parent == source and path.suffix == ".py":
            shutil.copyfile(path, work / path.name)

    def run(script, *args, log=None):
        # The sibling imports need the script directory on sys.path.
        out = subprocess.check_output(
            [sys.executable, "-X", "utf8", "-EsB", script + ".py", *args], cwd=work)
        if log is not None:
            compare(source, log, out)
        return out

    def match(*files):
        for name in files:
            compare(source, name, (work / name).read_bytes())

    print(f"Replaying {packet}", flush=True)
    if packet == "transfer":
        # Mirror verify.sh. Only the first command feeds its stdout to another script.
        (work / "results.json").write_bytes(run("replay"))
        run("classify")
        run("inversion")
        run("check_inversion", log="independent.txt")
        run("family", log="family.txt")
        run("generic", log="generic.txt")
        run("check_family", log="family_check.txt")
        match("results.json", "orbits.json", "inversion.json", "family_lifts.json")
        shutil.copyfile(source / "Transfer.lean", work / "Transfer.lean")
        out = subprocess.check_output(
            ["lean", "+leanprover/lean4:v4.37.1", "-j2", "Transfer.lean"], cwd=work)
        compare(source, "lean-log.txt", out)
    elif packet == "structural":
        for name in ("paired", "residual", "obstructions", "allframes", "verify_frames",
                     "escape", "replay", "solve", "projectors"):
            flags = ["--csv"] if name in {"paired", "residual", "allframes"} else []
            run(name, *flags, log=name + ".txt")
        match("paired-endpoints.csv", "paired-residual.csv", "affine-pivots.csv",
              "frame-pivots.csv")
    elif packet == "termination":
        for name in ("paired-endpoints.csv", "expand.cpp"):
            shutil.copyfile(source / name, work / name)
        for name in ("verify", "obstruction", "gluing", "split", "frames", "face_probe", "decode"):
            run(name, log=name + ".txt")
        match("points.tsv", "frames.tsv")
        check_expansion(source, work, compiler)
    elif packet == "loop":
        run("fixture")
        match("pentads.csv")
        # From here the solver receives the input and has no access to the fixture module.
        (work / "fixture.py").unlink()
        run("solve", log="solve.txt")
        match("filling.csv", "moves.json")
        for name in ("check", "extend", "universal", "rectangles", "endpoints", "stars", "lift"):
            run(name, log=name + ".txt")
    print(f"PASS {packet}", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--all", action="store_true", help="run all four early replays")
    group.add_argument("--project", choices=PACKETS, action="append", help="repeat to select several")
    parser.add_argument("--cxx", default=os.environ.get("CXX", "g++"),
                        help="C++20 compiler executable for termination (g++ or clang++)")
    args = parser.parse_args()
    selected = PACKETS if args.all else dict.fromkeys(args.project)
    compiler = shutil.which(args.cxx)
    if "termination" in selected and not compiler:
        parser.error(f"Cannot find {args.cxx}. Provide the compiler location using --cxx.")
    if compiler:
        compiler = str(Path(compiler).absolute())
    inputs = runpy.run_path(str(ROOT / "tools/check.py"))["manifest"]()
    for packet in selected:
        with tempfile.TemporaryDirectory() as temp:
            replay(packet, inputs, Path(temp).resolve(), compiler)


if __name__ == "__main__":
    main()
