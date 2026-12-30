"""Audit the stable primitive project, including the imported OAI modules.

Run lake build first. Then run python -X utf8 -IB verify_weights.py ../scratch.
The directory given on the command line is for intermediate exports.
The independent check requires leanexport, nanoda_bin and leanchecker-paranoid.
"""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

endpoints = [
    "WeightProof.weight_one", "WeightProof.eigen_range",
    "WeightProof.Certificates.test_iff", "WeightProof.abelian_zero",
    "WeightProof.integral_test", "WeightProof.Integral.sq_compat",
    "WeightProof.Integral.psi_agrees", "WeightProof.all_fields_iff",
    "WeightProof.Bounded.all_generated", "WeightProof.Change.on_psi",
    "WeightProof.Bounded.algebraic", "WeightProof.Bounded.characteristic_zero",
    "WeightProof.Transfer.faithful", "WeightProof.Specialization.injective",
    "WeightProof.Specialization.closure_all",
    "WeightProof.Modular.locally_finite_homology", "WeightProof.Modular.graded_homology",
    "WeightProof.Modular.integer_intertwiner", "WeightProof.Modular.smith_prime",
    "WeightProof.Modular.reduced", "WeightProof.Modular.fwd_char",
    "WeightProof.Modular.eigen_range", "WeightProof.weight_one_field",
    "WeightProof.weights_ge_two_iff"
]


def inventory():
    """Match each source theorem to the compiler's fully qualified name."""
    lib = Path(".lake/build/lib/lean")
    known = json.loads(Path("source-hashes.json").read_text(encoding="utf-8"))
    actual = {p.as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in sorted(Path("OAI").rglob("*.lean"))}
    if known != actual:
        raise ValueError("Upstream source hash mismatch")
    print(f"{len(known)} OAI modules verified against the bundled manifest", flush=True)
    files = ([Path("WeightProof.lean")] + sorted(Path("WeightProof").rglob("*.lean"))
             + [Path(k) for k in sorted(actual)])
    imports, rows = {}, {}
    for src in files:
        module = ".".join(src.with_suffix("").parts)
        ix = lib / (module.replace(".", "/") + ".ilean")
        data = json.loads(ix.read_text(encoding="utf-8"))
        if data["module"] != module or module in imports:
            raise ValueError(f"Bad or repeated module {module}")
        imports[module] = {m[0] for m in data["directImports"]}
        lines = src.read_text(encoding="utf-8").splitlines()
        # The declarations map can omit an otherwise unused public theorem.
        # The references map still records its definition site in Lean 4.35.
        defs = {n: p[-4:] for n, p in data["decls"].items()}
        for raw, ref in data["references"].items():
            if ref.get("definition"):
                c = json.loads(raw).get("c", {})
                if c.get("m") == module:
                    defs[c["n"]] = ref["definition"][:4]
        found = set()
        for name, (i, j, h, t) in defs.items():
            if not re.search(r"\b(?:theorem|lemma)\s*$", lines[i][:j]):
                continue
            if (i != h or not name.endswith("." + lines[i][j:t]) or
                    name in rows or i in found):
                raise ValueError(f"Check theorem at {src}:{i+1} ({name})")
            found.add(i)
            filename = src.as_posix()
            rows[name] = (module, filename, i+1)
        # All named theorem declarations in this project start on their own line.
        pattern = r"^ *(?:@.* )?(?:(?:noncomputable|private|protected|public) )*(?:theorem|lemma) "
        expected = {i for i, line in enumerate(lines) if re.match(pattern, line)}
        if found != expected:
            raise ValueError(f"Unmatched theorem lines in {src} at {sorted(i+1 for i in found ^ expected)}")
    def closure(root):
        seen, todo = set(), [root]
        while todo:
            mod = todo.pop()
            if mod in seen:
                continue
            seen.add(mod)
            todo.extend(imports[mod] & imports.keys())
        return seen
    first = closure("WeightProof")
    if first != imports.keys():
        raise ValueError(f"Check root coverage {sorted(imports.keys() - first)}")
    if missing := set(endpoints) - rows.keys():
        raise ValueError(f"Missing selected endpoints {sorted(missing)}")
    print(f"{len(files)} Lean source files in the root closure, {len(rows)} named theorems", flush=True)
    return rows


def export(out, module, names):
    env = ["lake", "env"]
    out.mkdir(exist_ok=True, parents=True)
    file = out/"weights.ndjson"
    command = env+["leanexport", module, "--"]+names
    print(f"Exporting {module} with {len(names)} theorems", flush=True)
    with file.open("wb") as fd:
        subprocess.run(command, check=True, stdout=fd)
    with file.open("rb") as fd:
        print(file.stat().st_size, hashlib.file_digest(fd, "sha256").hexdigest(), flush=True)
    config, text = out/"nanoda.json", out/"statements.txt"
    data = dict(export_file_path=str(file), permitted_axioms=["propext", "Classical.choice", "Quot.sound"],
                unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                pp_declars=names, pp_output_path=str(text), pp_to_stdout=False,
                pp_options={"proofs": False}, print_success_message=True)
    config.write_text(json.dumps(data, indent=2), encoding="utf-8")
    text.write_text("", encoding="utf-8")
    subprocess.run(env+["nanoda_bin", str(config)], check=True)
    statements = text.read_text(encoding="utf-8")
    printed = re.findall(r"^theorem (\S+)", statements, re.M)
    printed = [k.split(".{")[0] for k in printed]
    if set(printed) != set(names) or len(printed) != len(names):
        raise ValueError(f"{module} missing {sorted(set(names) - set(printed))[:5]} "
                         f"extra {sorted(set(printed) - set(names))[:5]}")
    return statements


def batches(names):
    """Leave room in the Windows command line for Lake and the Lean path."""
    batch = []
    used = 0
    for name in names:
        size = len(name.encode("utf-16-le")) // 2 + 3
        if used + size > 26000 and batch:
            yield batch
            batch = []
            used = 0
        batch.append(name)
        used += size
    if batch:
        yield batch


def check(out):
    rows = inventory()
    out.mkdir(exist_ok=True, parents=True)
    main = endpoints + sorted(rows.keys() - set(endpoints))
    b = "\n".join(export(out/f"main-{i}", "WeightProof", group)
                  for i, group in enumerate(batches(main), 1))
    (out/"statements.txt").write_text(b, encoding="utf-8")
    table = ["source\tline\tvisibility\tmodule\ttheorem"]
    for k in sorted(rows, key=lambda a: rows[a][1:]):
        m, filename, line = rows[k]
        visibility = "private" if k.startswith("_private.") else "public"
        table.append(f"{filename}\t{line}\t{visibility}\t{m}\t{k}")
    (out/"theorems.tsv").write_text("\n".join(table)+"\n", encoding="utf-8")
    print(f"Nanoda checked {len(rows)} named endpoints", flush=True)
    command = ["lake", "env", "leanchecker-paranoid"]
    print(*command, flush=True)
    subprocess.run(command, check=True)
    print("paranoid replay succeeded", flush=True)


if __name__ == "__main__":
    check(Path(sys.argv[1]).resolve())
