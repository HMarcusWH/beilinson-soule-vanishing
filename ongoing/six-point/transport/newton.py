"""Replay the exterior coefficients and repetition factors in NewtonCircuit.lean.

The two systems below are deliberately different from the calculation
in Lean. One uses ordinary power moments and one uses coefficients of
rational functions with a single pole. Certificates are from RE2.
"""
import argparse
from fractions import Fraction as Q
import json
from math import comb
from pathlib import Path
import subprocess
import sys
import tempfile



SAVED = Path(__file__).with_name("newton.json")


def compact(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def matrix(a):
    return {"format": "encabulator/sparse-matrix-v1",
            "rows": len(a), "columns": len(a[0]),
            "entries": [[i, j, str(t)] for i, row in enumerate(a)
                        for j, t in enumerate(row) if t]}


def moments(d):
    return [[j**k for j in range(1, d+1)] for k in range(1, d+1)]


def euler(d, m):
    # i-th coefficient of (1+t)^m (t d/dt)^(k-1) [t/(1+t)].
    return [[sum((-1)**(j-1)*j**(k-1)*comb(m, i-j) for j in range(1, i+1))
             for i in range(1, d+1)] for k in range(1, d+1)]


def slope(d):
    return [Q((-1)**(j-1)*comb(d, j), j) for j in range(1, d+1)]


def square(d):
    # Coefficient 2i on the right of the functional equation,
    # after changing sign by (-1)^i.
    return [[2*(-1)**(i+j)*comb(d, 2*i-j) if 2*i >= j else 0
             for j in range(1, d+1)] for i in range(1, d+1)]


def coeffs(d, n, w):
    # Compute the first row of the spectral projector without
    # constructing the power moment or rational function basis.
    row = [Q(i == 1) for i in range(1, d+1)]
    a = square(d)
    for k in range(1, d+1):
        if k != w:
            row = [(sum(x*y for x, y in zip(row, col)) - 2**k * r)
                   / (2**w - 2**k) for r, col in zip(row, zip(*a))]
    # Multiply by (1+t)^(d-nd) in the truncated series ring.
    b = n*d-d
    return [sum(row[j]*(-1)**(j-i)*comb(b+j-i-1, j-i) for j in range(i, d))
            for i in range(d)]


def examples():
    # Include odd homological degrees and all allowable input ranks.
    for d in range(4, 11):
        yield f"d{d}_slope", moments(d), 1, slope(d)
        for w in range(2, d//2+1):
            for n in range(w, d+1):
                yield f"d{d}_w{w}_n{n}", euler(d, n*d), w, coeffs(d, n, w)


def run(args, reject=False):
    p = subprocess.run(args, text=True, capture_output=True, timeout=60, check=False)
    require(p.returncode == int(reject), (p.returncode, p.stdout, p.stderr))
    info = json.loads(p.stdout)
    if reject:
        require(info["kind"] == "certificate_rejected" and "differs" in info["error"], info)
    else:
        require(info["checked"] is True, info)
    return info


def replay(native=None, checker=None, update=False):
    require(not update or (native and checker), "regeneration requires both binaries")
    stored = {} if update else json.loads(SAVED.read_text(encoding="utf-8"))
    results = {}
    with tempfile.TemporaryDirectory() as work:
        mat, rhs, cert = (Path(work) / x for x in ("matrix.json", "rhs.json", "cert.json"))
        for label, a, w, expected in examples():
            b = [str(int(i+1 == w)) for i in range(len(a))]
            mat.write_text(compact(matrix(a)), encoding="utf-8")
            rhs.write_text(compact(b), encoding="utf-8")
            if native:
                run([native, "solve", mat, rhs, "--out", cert])
                receipt = json.loads(cert.read_text(encoding="utf-8"))
            else:
                receipt = stored[label]
                cert.write_text(compact(receipt), encoding="utf-8")
            require(receipt["kind"] == "solve", label)
            x = receipt["certificate"]["solution"]
            require(x == [[i, str(v)] for i, v in enumerate(expected) if v], (label, x, expected))
            ax = [sum(t*u for t, u in zip(row, expected)) for row in a]
            require(ax == list(map(Q, b)), (label, ax, b))
            if checker:
                command = [sys.executable, "-IB", checker, cert, mat, rhs]
                ok = run(command)
                require(ok["replay"]["verdict"] == "solution", (label, ok))
                bad = json.loads(compact(receipt))
                lead = bad["certificate"]["solution"][0]
                lead[1] = str(-Q(lead[1]))
                cert.write_text(compact(bad), encoding="utf-8")
                run(command, True)
            results[label] = receipt
    if update:
        SAVED.write_text(compact(results)+"\n", encoding="utf-8", newline="\n")
    else:
        require(results == stored, "unexpected system list or changed certificate")
    print(len(results), "exact systems in degrees 4 through 10 agree with the projector")
    if native:
        print(len(results), "RE2 solve certificates regenerated")
    if checker:
        print(len(results), "independent replays and", len(results), "sign errors rejected")
    print("d=4 slopes", *map(str, slope(4)))
    for n in range(2, 5):
        print(f"d=4 n={n} w=2 rank={comb(4*n,4)} exterior factors", *map(str, coeffs(4,n,2)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, help="path to encabulator-linear")
    parser.add_argument("--checker", type=Path, help="path to RE2 verification/check_linear.py")
    parser.add_argument("--update", action="store_true", help="replace the saved solve certificates")
    args = parser.parse_args()
    replay(args.native, args.checker, args.update)


if __name__ == "__main__":
    main()
