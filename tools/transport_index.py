"""Cross-check a recorded joint Lean audit against its sources and theorem index.

Run from any directory. This is a structural check of a recorded build.
It does not run Lean, reconstruct an export or verify a proof.
"""

from argparse import ArgumentParser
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


def sources(conf):
    records = iter(line for line in (RECORD / "axioms.txt").read_text(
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


def partition(conf, names):
    require(len(set(names)) == len(names) == conf["ENDPOINTS"],
            "Unexpected number of distinct theorems")
    batches = []
    with redirect_stdout(StringIO()):
        conf["check_batches"](lambda _, __, group: batches.append(group),
                              None, "SixPointAudit", names)
    require([n for group in batches for n in group] == names, "Export order mismatch")
    log = (RECORD / "lean.log").read_text(encoding="utf-8")
    headings = re.findall(r"^Checking batch (\d+)/(\d+)$", log, re.M)
    require(headings == [(str(j+1), str(len(batches))) for j in range(len(batches))],
            "Unexpected export partitions")
    blocks = re.split(r"^Checking batch \d+/\d+$", log, flags=re.M)[1:]
    for j, (block, batch) in enumerate(zip(blocks, batches, strict=True), 1):
        for line in (f"Exporting SixPointAudit with {len(batch)} theorems",
                     f"Nanoda checked {len(batch)} endpoints",
                     "Lean paranoid checked the export"):
            require(block.splitlines().count(line) == 1, f"Batch {j} needs {line}")
    require(f"Checked all {len(names)} theorems across {len(batches)} exports"
            in log.splitlines(), "Missing joint export total")
    return [j for j, group in enumerate(batches, 1) for _ in group]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true",
                        help="After a fresh audit, regenerate the index and source digests")
    opt = parser.parse_args()
    conf = runpy.run_path(str(FOLDER / "audit.py"))
    rows, digests = sources(conf)
    numbers = partition(conf, [row[0] for row in rows])
    header = "name\tsource\tline\tbatch\taxioms\n"
    data = header + "".join(f"{name}\t{path}\t{line}\t{batch}\t{axioms}\n"
                            for (name, path, line, axioms), batch
                            in zip(rows, numbers, strict=True))
    for file, text in (("sources.sha256", digests), ("theorems.tsv", data)):
        path = RECORD / file
        if opt.write:
            path.write_bytes(text.encode("utf-8"))
        else:
            require(path.read_bytes() == text.encode("utf-8"),
                    f"{file} differs from the current sources and recorded audit")
    print(f"{len(conf['MODULES'])} source files, {len(rows)} theorems, "
          f"{len(set(numbers))} recorded exports, index {'written' if opt.write else 'verified'}")


if __name__ == "__main__":
    main()
