"""Build the three Lean files and check their joint export in a temporary directory."""

import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1] / "projects" / "lean-k-theory"
CHECKER = HERE.parent / "finite-enlargement" / "lean" / "check_enlargement.py"


def main():
    os.chdir(PROJECT)
    subprocess.run(["lake", "build", "WeightProof"], check=True)
    with tempfile.TemporaryDirectory() as work:
        out = Path(work).resolve()
        os.environ["LEAN_PATH"] = os.pathsep.join([str(out)] + (
            [os.environ["LEAN_PATH"]] if os.getenv("LEAN_PATH") else []))

        def build(src):
            subprocess.run(["lake", "env", "lean", "-DwarningAsError=true",
                            f"--root={src.parent}", "-o", str(out / (src.stem+".olean")),
                            str(src)], check=True)

        imports, names = [], []
        for module in ("Descent", "Patterns", "Tensor"):
            src = HERE / (module + ".lean")
            source = src.read_text(encoding="utf-8")
            ns, = re.findall(r"^namespace (\S+)", source, re.M)
            expected = [ns+"."+s for s in re.findall(r"^theorem (\w+)", source, re.M)]
            printed = [s if "." in s else ns+"."+s
                       for s in re.findall(r"^#print axioms (\S+)", source, re.M)]
            if expected != printed:
                raise ValueError(f"{module} theorem list mismatch")
            build(src)
            imports.append(f"import {module}\n")
            names.extend(printed)
        if len(set(names)) != 16:
            raise ValueError("expected 16 distinct theorems")
        joint = out / "SixPointAudit.lean"
        joint.write_text("".join(imports), encoding="utf-8")
        build(joint)
        check_export = runpy.run_path(str(CHECKER))["export"]
        check_export(out, joint.stem, names)


if __name__ == "__main__":
    main()
