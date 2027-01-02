"""Check the full d=4, c=5 matrix with RE2 and solve its contracted system."""
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
models = runpy.run_path(str(HERE/"control.py"))
panels = runpy.run_path(str(HERE/"panels.py"))
execute, require = panels["execute"], models["require"]


def matrix(rows):
    names = sorted({j for r in rows for j in r})
    index = {name: j for j, name in enumerate(names)}
    return {"format": "encabulator/sparse-matrix-v1", "rows": len(rows),
            "columns": len(names), "entries": [
                [i, index[j], str(r[j])] for i, r in enumerate(rows) for j in sorted(r)]}


def encode(m):
    return json.dumps(m, separators=(",", ":")).encode("ascii")


def full_receipt(m, weights, pivots):
    n = len(weights)
    require(len(pivots) == n-1 and {j for _, j in pivots} == set(range(1, n)), "wrong pivots")
    kernel = [[i, str(Fraction(w, weights[0]))] for i, w in enumerate(weights)]
    return {"format": "encabulator/linear-certificate-v1", "kind": "rank",
            "matrix_sha256": sha256(encode(m)).hexdigest(),
            "certificate": {"rank": n-1, "prime": 2147483647,
                            "minor": {"rows": [i for i, _ in pivots],
                                      "columns": [j for _, j in pivots]},
                            "kernel": {"free_columns": [0], "vectors": [kernel]}}}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, required=True)
    parser.add_argument("--checker", type=Path, required=True)
    args = parser.parse_args()
    _, rows, weights = models["main_case"](4, 5)
    collect = {"minor": [], "systems": []}
    models["contract"](rows, weights, collect)
    require(len(collect["systems"]) == 2, "unexpected round count")
    m = matrix(rows)
    full = full_receipt(m, weights, collect["minor"])
    small = matrix(collect["systems"][1])
    require((m["rows"], m["columns"]) == (12648, 4644), "full dimensions")
    require((small["rows"], small["columns"]) == (336, 15), "contracted dimensions")
    with tempfile.TemporaryDirectory() as work:
        mat, cert = (Path(work) / x for x in ("matrix.json", "cert.json"))
        mat.write_bytes(encode(small))
        info = execute([args.native, "rank", mat, "--out", cert])
        require(info["rank"] == 14, "contracted rank")
        cmd = [sys.executable, "-IB", args.checker, cert, mat]
        for kind in ("contracted", "full"):
            if kind == "full":
                mat.write_bytes(encode(m))
                cert.write_bytes(encode(full))
            ok = execute(cmd)
            require(ok["replay"]["rank"] == (14 if kind == "contracted" else 4643), ok)
            print(kind, ok["replay"], "certificate", ok["certificate_sha256"])
        bad = full["certificate"]["minor"]["rows"]
        bad[-1] = bad[0]
        cert.write_bytes(encode(full))
        damaged = subprocess.run(cmd, capture_output=True, text=True, timeout=60, check=False)
        require(damaged.returncode == 1 and json.loads(damaged.stdout)["kind"] == "certificate_rejected",
                "duplicate pivot survived")
        print("Duplicated pivot rejected")


if __name__ == "__main__":
    main()
