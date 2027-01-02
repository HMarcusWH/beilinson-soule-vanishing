"""Inspect or build the independent Lake roots listed in lean-projects.csv.

With no selection this checks only the catalogue and pinned source metadata.
Select one or more projects, or --all, to build. Use --exports to run the
independent proof checkers. The six-point extension has its own audit.py.
"""

from argparse import ArgumentParser
from contextlib import chdir
import csv
import json
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "tools" / "lean-projects.csv"
SHARED = ROOT / "ongoing" / "finite-enlargement" / "lean" / "check_enlargement.py"
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def discover():
    # Ignore tool caches even if they contain entire dependency checkouts.
    for top in ("foundation", "projects", "ongoing", "contributions"):
        for parent, dirs, files in os.walk(ROOT / top):
            dirs[:] = [d for d in dirs if not d.startswith(".")
                       and d not in ("__pycache__", "scratch")]
            if set(files) & {"lean-toolchain", "lakefile.toml", "lakefile.lean"}:
                yield Path(parent).relative_to(ROOT).as_posix()


def queries(row):
    source = (ROOT / row["directory"] / row["entry"]).read_text(encoding="utf-8")
    return re.findall(r"^#print axioms (\S+)", source, re.M)


def catalogue():
    with TABLE.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    names = {row["project"] for row in rows}
    dirs = {row["directory"] for row in rows}
    require(rows and len(dirs) == len(names) == len(rows), "Empty or repeated Lake project")
    found = set(discover())
    require(dirs == found, f"Lake catalogue mismatch: {sorted(dirs ^ found)}")
    pins = None
    for row in rows:
        path = ROOT / row["directory"]
        project = row["project"]
        toolchain = (path / "lean-toolchain").read_text(encoding="utf-8").strip()
        require(toolchain == row["toolchain"], f"{project}: wrong toolchain")
        lake = tomllib.loads((path / "lakefile.toml").read_text(encoding="utf-8"))
        manifest = json.loads((path / "lake-manifest.json").read_bytes())
        require(lake["name"] == manifest["name"], f"{project}: wrong Lake manifest")
        targets = {lib["name"] for lib in lake["lean_lib"]}
        selected = row["build_target"].split() or lake["defaultTargets"]
        require(selected and set(selected) <= targets, f"{project}: unlisted build target")
        packages = {(p["name"], p["url"], p["rev"]) for p in manifest["packages"]}
        if pins is None:
            pins = packages
        require(packages == pins and len(packages) == len(manifest["packages"]) == 9
                and ("mathlib", "https://github.com/leanprover-community/mathlib4", MATHLIB)
                in packages, f"{project}: dependency revision mismatch")
        require((ROOT / row["guide"]).is_file(), f"{project}: missing guide")
        names = queries(row)
        require(len(names) == len(set(names)) == int(row["axiom_queries"]),
                f"{project}: wrong axiom query count")
        verifier = row["verifier"]
        if verifier:
            require(Path(verifier).name == verifier and (path / verifier).is_file()
                    and verifier.endswith(".py"), f"{project}: invalid verifier")
        else:
            require(project == "structural-replay" and names, f"{project}: missing verifier")
    return rows


def check_inventory(row, out):
    """Reuse the large projects' compiler inventories and check one closure at a time."""
    verifier = runpy.run_path(row["verifier"])
    entries = verifier["inventory"]()
    root = Path(row["entry"]).stem
    # The two incidence archives give BSCountermodel its own, incompatible definitions.
    other = sorted(k for k, (module, _, _) in entries.items() if module == "BSCountermodel")
    first = verifier["endpoints"]
    main = first + sorted(entries.keys() - set(other) - set(first))
    groups = [("BSCountermodel", other)] if other else []
    groups.extend((root, names) for names in verifier["batches"](main))
    names = [name for _, group in groups for name in group]
    require(set(names) == set(entries) and len(names) == len(entries),
            f"{root}: inventory partition mismatch")
    export = runpy.run_path(str(SHARED))["export"]
    for module, group in groups:
        export(out, module, group)
    print(f"{len(names)} inventoried theorems across {len(groups)} exports", flush=True)


def check_project(row, exports):
    project, entry = row["project"], row["entry"]
    names = queries(row)
    # Some imported libraries contain modules outside the audit's dependency closure.
    targets = row["build_target"].split()
    print(f"Building {project} in {row['directory']}", flush=True)
    with chdir(ROOT / row["directory"]):
        subprocess.run(["lake", "build", *targets], check=True)
        if names:
            cmd = ["lake", "env", "lean"]
            # The first transfer package has a standalone entry outside its Lake targets.
            if exports and not row["verifier"]:
                cmd += ["-o", f".lake/build/lib/lean/{Path(entry).stem}.olean"]
            result = subprocess.run([*cmd, entry], stdout=subprocess.PIPE)
            text = result.stdout.decode("utf-8", errors="replace")
            print(text, end="", flush=True)
            result.check_returncode()
            reported = re.findall(r"^'([^']+)' (?:depends on axioms: |does not depend)", text, re.M)
            require(reported == names, f"{project}: compiler axiom reports do not match queries")
        if exports:
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp).resolve()
                if not names:
                    check_inventory(row, out)
                elif row["verifier"]:
                    subprocess.run([sys.executable, "-X", "utf8", "-IB",
                                    row["verifier"], str(out)], check=True)
                else:
                    runpy.run_path(str(SHARED))["export"](out, Path(entry).stem, names)
    print(f"PASS {project} ({len(names)} entry queries"
          f"{', exports checked' if exports else ''})", flush=True)


def check_supplements(re2):
    """Elaborate the ten standalone inputs, using the original toolchain for each set."""
    boardman = "companions/boardman/lean"
    tree = subprocess.check_output(["git", "-C", str(re2), "rev-parse", f"HEAD:{boardman}"],
                                   text=True).strip()
    require(tree == "65106cb118207ffcb6d5aff9f283ad46bcb52309",
            "Use the Boardman sources at RE2 revision 9f10857a")
    subprocess.run(["git", "-C", str(re2), "diff", "--quiet", "HEAD", "--", boardman], check=True)
    deps = ("Boardman", "CompositionData", "Composition", "ObstructionTransport",
            "QuotientLayers", "ObstructionIso", "FilteredContraction", "IndexedCompression",
            "IntegralCoordinates", "CompressionLayers", "Completion")
    historical = sorted((ROOT / "foundation/checks").glob("alpha11-*/*.lean"))
    briefs = [ROOT / "contributions/re2/Reduction.lean", ROOT / "contributions/transfer/Transfer.lean"]
    generated = sorted((ROOT / "foundation/checks/bs-obstruction").glob("*.lean"))
    require(len(historical) == 3 and len(generated) == 5, "Supplemental file inventory changed")

    with tempfile.TemporaryDirectory() as work:
        out = Path(work).resolve()

        def run(src, version, dependency=False):
            args = ["lean", f"+leanprover/lean4:v{version}", "-j2", f"--root={src.parent}"]
            if dependency:
                args.extend(["-o", str(out / (src.stem + ".olean"))])
            print(f"Lean {version} {src.name}", flush=True)
            result = subprocess.run([*args, str(src)], env={**os.environ, "LEAN_PATH": str(out)},
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            text = result.stdout.decode("utf-8", errors="replace")
            print(text, end="", flush=True)
            result.check_returncode()
            require("declaration uses" not in text and "sorryAx" not in text,
                    f"{src.name}: incomplete proof")
            expected = len(re.findall(r"^#print axioms ", src.read_text(encoding="utf-8"), re.M))
            require(len(re.findall(r"^'[^']+' (?:depends on axioms|does not depend)", text, re.M))
                    == expected, f"{src.name}: missing axiom output")

        for src in historical:
            run(src, "4.35.0")
        for src in briefs:
            run(src, "4.37.1")
        for module in deps:
            run(re2 / boardman / f"{module}.lean", "4.37.1", dependency=True)
        for src in generated:
            run(src, "4.37.1")
    print("PASS 10 supplemental Lean files (compiler only)")


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--all", action="store_true", help="build every listed project in order")
    group.add_argument("--project", action="append", metavar="NAME",
                       help="select a project for building, repeat to select several")
    group.add_argument("--standalone", type=Path, metavar="RE2",
                       help="compile ten additional files using RE2 9f10857a for the imports")
    parser.add_argument("--exports", action="store_true",
                        help="also export proofs and run Nanoda and Lean paranoid")
    parser.add_argument("--list", action="store_true", help="show project names and directories")
    args = parser.parse_args()
    if args.exports and not (args.all or args.project):
        parser.error("--exports requires --project NAME or --all")
    rows = catalogue()
    wanted = set(args.project or [])
    unknown = wanted - {row["project"] for row in rows}
    if unknown:
        parser.error(f"unknown projects {sorted(unknown)}. Use --list to see the catalogue")
    if args.standalone:
        check_supplements(args.standalone.resolve())
        return
    count = sum(int(row["axiom_queries"]) for row in rows)
    print(f"{len(rows)} Lake roots and {count} entry queries verified in the catalogue", flush=True)
    for row in rows:
        if args.list:
            print(row["project"], row["directory"], row["entry"], sep="\t")
        if args.all or row["project"] in wanted:
            check_project(row, args.exports)


if __name__ == "__main__":
    main()
