"""Audit new statements using two checkers on the same closed theorem export."""
from pathlib import Path
import hashlib, json, re, subprocess, sys
def export(out, module, names):
    env = ["lake", "env"]
    out.mkdir(exist_ok=True, parents=True)
    file = out/"research.ndjson"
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
    print("Nanoda checked",len(names),"endpoints",flush=True)
    subprocess.run(env+["leanchecker-paranoid","--from-export",str(file)], check=True)
    print("Lean paranoid checked the export",flush=True)
    return statements


if __name__=="__main__":
    files=sorted(Path("Research").glob("*.lean"))
    names=re.findall(r"^#print axioms (\S+)",Path("HeightAudit.lean").read_text(encoding="utf-8"),re.M)
    raw=[]
    for f in files:
        if f.stem in ["HeightJacobian","HeightBounds","HeightMinors","HeightPlaces","HeightOrders","HeightLog","HeightEndpoint","HeightParameters","HeightFractions","HeightLine","HeightArc","HeightEqual","HeightQuotient","HeightVariables","HeightIndependence","HeightTriangles","HeightTripling","HeightObstruction","HeightBasis","HeightGolden"]:
            raw.extend(re.findall(r"^theorem (\S+)", f.read_text(encoding="utf-8"),re.M))
    if len(set(names))!=128 or len(raw)!=len(names) or not all(any(n.endswith("."+r) for n in names) for r in raw):
        raise SystemExit("Check theorem list against sources")
    export(Path(sys.argv[1]).resolve(),"HeightAudit",names)
