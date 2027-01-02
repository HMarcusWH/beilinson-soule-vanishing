"""Cross-check a recorded joint Lean audit against its sources and theorem index.

Run from any directory. This is a structural check of a recorded build.
It does not run Lean, reconstruct an export or verify a proof.
"""

from argparse import ArgumentParser
from collections import Counter
from contextlib import redirect_stdout
import hashlib
from io import StringIO
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
FOLDER = ROOT / "ongoing" / "six-point"
RECORD = ROOT / "checks" / "2027-01-01-transport"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


# Start each topic at a module in audit order. Each file belongs to one topic.
TOPICS = (
    ("Descent", "Six-point support and stable witnesses", "Stable.md"),
    ("KernelPrism", "Rank descent and circuit bounds", "Circuits.md"),
    ("Fresh", "Separated circuits and padding", "Full.md"),
    ("AnchorSets", "Panels and support bounds", "transport/README.md#two-different-support-tests"),
    ("AnchorTransport", "Loop groups and transport", "transport/README.md#what-to-compute-from-an-input"),
    ("GridBasic", "Grids and diagonal images", "transport/Torus.md"),
    ("ShearCoinvariants", "Shears and invariant flags", "transport/Flags.md"),
    ("PolarSpace", "Weight detection and products", "transport/Weights.md"),
    ("OneFilter", "From witnesses to one ordinary cycle", "transport/OneCycle.md"),
    ("FrameFaces", "Frames and fixed ranks", "transport/Stability.md"),
    ("NewtonCopies", "Projectors by finite differences", "transport/Newton.md"),
    ("RankSigns", "Removing the top rank", "transport/Rank.md"),
    ("PaintEval", "Configurations and rank descent", "transport/Configurations.md"),
    ("PlaneRelative", "The projective plane and degree four", "transport/Plane.md"),
    ("FieldSource", "Finite fields and specialization", "transport/Finite.md"),
    ("TwinField", "Independent outputs", "transport/Independent.md"),
    ("PassBox", "Relative chains and products", "transport/amplification/"),
    ("SlotPair", "Index pairing", "transport/Index.md"),
    ("EdgeLine", "One degree per weight", "transport/Degrees.md"),
    ("CoinFractions", "Coinvariants and finite diagrams", "transport/Comparison.md"),
    ("BasesSigned", "Signed bases", "transport/Comparison.md"),
    ("ConfigWords", "Configurations and homology", "transport/Comparison.md"),
    ("HornIndex", "Matching two lists", "transport/FiniteMoves.md"),
    ("HornMatrices", "Subgroups and face matches", "transport/Routes.md"),
    ("CofactorIdentity", "Cofactors and finite covers", "transport/Colours.md"),
    ("SheetMatch", "Sheets and coefficient spaces", "transport/Colours.md"),
    ("TraceWords", "Trace and spectral tests", "transport/Spectra.md"),
    ("OrderedPeaks", "Separate face cancellation", "transport/Trades.md"),
    ("TrilogCoordinates", "Trilogarithm specialization", "transport/trilogarithm/"),
    ("JetCost", "Local fillings", "transport/jets/"),
    ("WordPaths", "Word functions", "transport/words/"),
)

def require(ok, message):
    if not ok:
        raise SystemExit(message)


def recorded_axioms(name, record):
    prefix = f"'{name}' "
    require(record.startswith(prefix), f"Wrong axiom entry for {name}: {record}")
    text = record[len(prefix):]
    if text == "does not depend on any axioms":
        return "none"
    match = re.fullmatch(r"depends on axioms: \[([^\]]+)\]", text)
    require(match, f"Malformed axiom report for {name}")
    axioms = match[1].split(", ")
    require(set(axioms) <= ALLOWED, f"Additional axiom reported for {name}")
    return ",".join(axioms)


def sources(conf, record=RECORD):
    records = iter(line for line in (record / "axioms.txt").read_text(
        encoding="utf-8").splitlines() if line)
    modules = conf["MODULES"]
    require(len(modules) == len(set(modules)), "Repeated module in the audit")
    require(set(modules) == {p.stem for p in FOLDER.glob("*.lean")},
            "The audit and Lean file list differ")
    rows, digests, seen = [], [], set()
    for module in modules:
        path = FOLDER / (module + ".lean")
        rel = path.relative_to(ROOT).as_posix()
        data = path.read_bytes()
        digests.append(f"{hashlib.sha256(data).hexdigest()}  {rel}\n")
        text = data.decode("utf-8")
        deps = set(re.findall(r"^import (\S+)", text, re.M)) & set(modules)
        require(deps <= seen, f"Wrong import order at {module}")
        seen.add(module)
        namespace, = re.findall(r"^namespace (\S+)", text, re.M)
        names = [(namespace + "." + m[1], text.count("\n", 0, m.start()) + 1)
                 for m in re.finditer(r"^theorem (\w+)", text, re.M)]
        queries = [n if "." in n else namespace + "." + n for n in
                   re.findall(r"^#print axioms (\S+)", text, re.M)]
        require(queries == [n for n, _ in names], f"Wrong axiom queries in {module}")
        require(next(records, None) == path.name, f"Missing axiom report at {module}")
        for name, lineno in names:
            axioms = recorded_axioms(name, next(records, ""))
            rows.append((name, rel, lineno, axioms))
    require(next(records, None) is None, "Trailing axiom reports")
    return rows, "".join(digests)


def partition(conf, names, record=RECORD):
    require(len(set(names)) == len(names) == conf["ENDPOINTS"],
            "Unexpected number of distinct theorems")
    batches = []
    with redirect_stdout(StringIO()):
        conf["check_batches"](lambda _, __, group: batches.append(group),
                              None, "SixPointAudit", names)
    require([n for group in batches for n in group] == names, "Export order mismatch")
    log = (record / "lean.log").read_text(encoding="utf-8")
    headings = re.findall(r"^Checking batch (\d+)/(\d+)$", log, re.M)
    require(headings == [(str(j+1), str(len(batches))) for j in range(len(batches))],
            "Unexpected export partitions")
    blocks = re.split(r"^Checking batch \d+/\d+$", log, flags=re.M)[1:]
    for j, (block, batch) in enumerate(zip(blocks, batches, strict=True), 1):
        for line in (f"Exporting SixPointAudit with {len(batch)} theorems",
                     f"Nanoda checked {len(batch)} endpoints",
                     "Lean paranoid checked the export"):
            require(block.splitlines().count(line) == 1, f"Batch {j} needs {line}")
        require(len(re.findall(r"^\d+ [a-f0-9]{64}$", block, re.M)) == 1,
                f"Batch {j} needs an export size and digest")
        require(len(re.findall(r"^Checked \d+ declarations with no errors$", block, re.M)) == 1,
                f"Batch {j} is missing the Nanoda success record")
        require(block.splitlines().count("Lean default kernel accepts the solution") == 1,
                f"Batch {j} is missing kernel acceptance")
    require(f"Checked all {len(names)} theorems across {len(batches)} exports"
            in log.splitlines(), "Missing joint export total")
    return [j for j, group in enumerate(batches, 1) for _ in group]


def module_guide(conf, rows):
    modules = conf["MODULES"]
    positions = [modules.index(first) for first, _, _ in TOPICS] + [len(modules)]
    require(positions[0] == 0 and positions == sorted(set(positions)),
            "Topic boundaries must partition all modules in audit order")
    counts = Counter(Path(row[1]).stem for row in rows)
    lines = ["# Lean modules by topic", "",
             "[Start here](README.md) · [Proof map](../../JANUARY.md) · "
             "[Theorem index](../../checks/2027-01-01-transport/theorems.tsv) · "
             "[Build instructions](../../REPRODUCING.md#january-proof-extension)", "",
             f"The extension contains **{len(modules):,} files** and **{len(rows):,} indexed "
             "public theorems**. The counts exclude private helpers, the base project and Mathlib. "
             "Topics follow the joint audit order. Each table lists direct imports "
             "within this extension.", "",
             "For a file and line number, search a theorem name or part of a filename "
             "from the repository root.", "",
             "```sh", "python -IB tools/transport_index.py --find WordConjugacy", "```", "",
             "## Topics", "", "| Topic | Files | Theorems | Reading |",
             "| --- | ---: | ---: | --- |"]
    sections = []
    for i, (_, topic, guide) in enumerate(TOPICS):
        group = modules[positions[i]:positions[i+1]]
        total = sum(counts[m] for m in group)
        slug = topic.lower().replace(" ", "-")
        lines.append(f"| [{topic}](#{slug}) | {len(group)} | {total} | [Guide]({guide}) |")
        sections.extend(["", f"## {topic}", "", f"[Read the guide]({guide}) · "
                         "[Back to topics](#topics)", "",
                         "| File | Theorems | Direct extension imports |", "| --- | ---: | --- |"])
        for module in group:
            data = (FOLDER / f"{module}.lean").read_text(encoding="utf-8")
            deps = [m for m in re.findall(r"^import (\S+)", data, re.M) if m in modules]
            imports = ", ".join(f"[{m}]({m}.lean)" for m in deps) or "—"
            sections.append(f"| [{module}]({module}.lean) | {counts[module]} | {imports} |")
    return "\n".join([*lines, *sections, "",
                      "_Generated by [transport_index.py](../../tools/transport_index.py)._", ""])


def earlier_coverage(record):
    """The first six-point release is included in the later joint audit."""
    earlier = ROOT / "checks" / "2027-01-01" / "lean.log"
    text = earlier.read_text(encoding="utf-8")
    pattern = r"^'(\S+)' (?:depends|does not depend)"
    initial = set(re.findall(pattern, text, re.M))
    current = (record / "axioms.txt").read_text(encoding="utf-8")
    require(len(initial) == 395 and initial <= set(re.findall(pattern, current, re.M)),
            "A PR 1 theorem is missing from the joint audit")


def check_run(record, modules):
    """The new driver records each successful compilation before starting exports."""
    log = (record / "lean.log").read_text(encoding="utf-8")
    steps = re.findall(r"^\[(\d+)/(\d+)\] (\w+)$", log, re.M)
    require([(int(i), int(n)) for i, n, _ in steps] ==
            [(i, len(modules)) for i in range(1, len(modules) + 1)]
            and {m for _, _, m in steps} == set(modules),
            "Incomplete module list in fresh audit")
    require(log.splitlines()[-1:] == ["Joint audit complete"], "Incomplete fresh audit")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--reports", type=Path, metavar="DIR",
                        help="compare a fresh audit against the published index")
    parser.add_argument("--write", action="store_true",
                        help="generate the theorem and module indexes from matching reports")
    parser.add_argument("--find", metavar="TEXT",
                        help="look up theorem names or module filenames, ignoring case")
    opt = parser.parse_args()
    conf = runpy.run_path(str(FOLDER / "audit.py"))
    record = opt.reports.resolve() if opt.reports else RECORD
    for name in ("lean.log", "axioms.txt", "sources.sha256"):
        require((record / name).is_file(), f"Missing audit report: {record / name}")
    if opt.reports:
        check_run(record, conf["MODULES"])
    rows, digests = sources(conf, record)
    earlier_coverage(record)
    require((record / "sources.sha256").read_bytes() == digests.encode("utf-8"),
            "sources.sha256 differs from the current Lean sources")
    numbers = partition(conf, [row[0] for row in rows], record)
    header = "name\tsource\tline\tbatch\taxioms\n"
    data = header + "".join(f"{name}\t{path}\t{line}\t{batch}\t{axioms}\n"
                            for (name, path, line, axioms), batch
                            in zip(rows, numbers, strict=True))
    guide = module_guide(conf, rows)
    if opt.write:
        (record / "theorems.tsv").write_bytes(data.encode("utf-8"))
        folder = record if opt.reports else FOLDER
        (folder / "MODULES.md").write_bytes(guide.encode("utf-8"))
    else:
        for path, text in ((RECORD / "theorems.tsv", data), (FOLDER / "MODULES.md", guide)):
            require(path.read_bytes() == text.encode("utf-8"),
                    f"{path.name} differs from the sources and audit")
        if opt.reports:
            for filename in ("sources.sha256", "axioms.txt"):
                require((record / filename).read_bytes() == (RECORD / filename).read_bytes(),
                        f"Fresh {filename} differs from the published report")
    print(f"{len(conf['MODULES'])} source files, {len(rows)} theorems, "
          f"{len(set(numbers))} recorded exports, indexes {'written' if opt.write else 'verified'}")
    if opt.find is not None:
        key = opt.find.casefold()
        matches = [(name, path, line) for name, path, line, _ in rows
                   if key in name.casefold() or key in Path(path).name.casefold()]
        require(matches, f"No matching theorem or module for {opt.find!r}")
        for name, path, line in matches:
            print(f"{path}:{line}  {name}")


if __name__ == "__main__":
    main()
