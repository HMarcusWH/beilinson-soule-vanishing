"""Check a polynomial syzygy, a split Jacobian on an elliptic arc, and exact degree-one jet costs."""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
import sys
import tempfile

SAVED = Path(__file__).with_name("contact.json")


def compact(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def sparse(columns, r):
    require(all(len(c) == r for c in columns), "bad shape")
    entries = sorted([i, j, str(v)] for j, c in enumerate(columns)
                     for i, v in enumerate(c) if v)
    return {"format": "encabulator/sparse-matrix-v1",
            "rows": r, "columns": len(columns), "entries": entries}


def verify(mat, solution, target):
    column, seen = [Q(0)]*mat["columns"], set()
    for j, v in solution:
        require(j not in seen and 0 <= j < len(column) and Q(v), "invalid sparse solution")
        column[j] = Q(v)
        seen.add(j)
    image = [Q(0)]*mat["rows"]
    for i, j, v in mat["entries"]:
        image[i] += Q(v)*column[j]
    require(image == target, "incorrect linear identity")
    return column


def doubling(k):
    # N = 2^k. Encode 1+t^e by e, including e=N for the identity.
    n = 2**k
    powers = [1 << j for j in range(k+1)]
    columns = []
    for e in powers:
        # In characteristic two (1+t^e)^2 = 1+t^(2e).
        f = min(n, e+e)
        columns.append([2*int(u == e)-int(u == f) for u in powers])
    target = [int(u == 1) for u in powers]
    # Check independently by sparse multiplication in the two jet rings.
    def square(s, cutoff):
        out = set()
        for i in s:
            for j in s:
                if i+j < cutoff:
                    out.symmetric_difference_update({i+j})
        return out
    arc, beyond = ({0, 1} if n > 1 else {0}), {0, 1}
    for _ in range(k):
        require(arc != {0}, "premature collapse")
        arc, beyond = square(arc, n), square(beyond, n+1)
    require(arc == {0} and beyond != {0}, "wrong contact order")
    def check(v):
        require(v == [Q(1, 2**min(i+1, k)) for i in range(k+1)],
                "not the claimed optimal filling")
    return sparse(columns, k+1), target, check


# Matrices in row-major order. Series are arrays of matrix coefficients.
def mul(x, y):
    return [x[2*i]*y[j]+x[2*i+1]*y[2+j] for i in range(2) for j in range(2)]


def add(*xs):
    return [sum(col) for col in zip(*xs, strict=True)]


def scale(c, x):
    return [c*z for z in x]


def sub(x, y):
    return add(x, scale(-1, y))


def basis(n, j):
    return [int(i == j) for i in range(n)]


def block(v):
    require(len(v) == 12, "matrix triple expected")
    return v[:4], v[4:8], v[8:]


def apply(cols, x):
    require(len(cols) == len(x), "incompatible dimensions")
    return add(*(scale(c, col) for c, col in zip(x, cols, strict=True)))


X, Y, Z = [1, 2, 0, 1], [1, 1, 1, 2], [2, -1, 1, 0]
A, D = mul(X, Y), mul(Y, Z)
require(mul(A, D) != mul(D, A), "commuting fixture")


def derivative(v):
    x, y, z = block(v)
    return (add(mul(x, Y), mul(X, y)) + add(mul(y, Z), mul(Y, z))
            + sub(mul(x, D), mul(A, z)))


def syzygy(v):
    f, g, h = block(v)
    return add(sub(h, mul(f, Z)), mul(X, g))


def splitting():
    # Flatten the columns of J U + V B = I with U of size 12x12 and V of size 12x4.
    J = [derivative(basis(12, j)) for j in range(12)]
    B = [syzygy(basis(12, j)) for j in range(12)]
    require(not any(any(apply(B, u)) for u in J), "B J is nonzero")
    cols = []
    for j in range(12):
        for i in range(12):
            cols.append([int(r == j)*v for r in range(12) for v in J[i]])
    for j in range(4):
        for i in range(12):
            cols.append([B[r][j]*v for r in range(12) for v in basis(12, i)])
    target = [v for j in range(12) for v in basis(12, j)]
    def check(w):
        U = [w[s:s+12] for s in range(0, 144, 12)]
        V = [w[s:s+12] for s in range(144, 192, 12)]
        for j in range(12):
            require(add(derivative(U[j]), apply(V, B[j])) == basis(12, j),
                    "splitting failed")
        lift(U, 32)
    return sparse(cols, len(target)), target, check


def product(x, y, i):
    return add(*(mul(x[j], y[i-j]) for j in range(i+1)))


def lift(U, order):
    # x=t and y(0)=1 on the elliptic curve y^2=x^3-x+1.
    zero = [Q(0)]*4
    y = [Q(1)]
    a, d = [A], [D]
    x, w, z = [X], [Y], [Z]
    require(mul(X, D) == mul(A, Z), "invalid initial point")
    for i in range(1, order):
        c = Q(int(i == 3)-int(i == 1))
        y.append((c-sum(y[j]*y[i-j] for j in range(1, i)))/2)
        require(sum(y[j]*y[i-j] for j in range(i+1)) == c, "curve equation")
        a.append(add(scale(y[i], [1, -1, 2, 0]), scale(i == 1, [0, 2, 1, -1])))
        d.append(add(scale(y[i], [1, 0, 2, 3]), scale(i == 1, [2, -1, 0, 1])))
        x.append(zero)
        w.append(zero)
        z.append(zero)
        def error(j):
            return (sub(product(x, w, j), a[j]) + sub(product(w, z, j), d[j])
                    + sub(product(x, d, j), product(a, z, j)))
        e = error(i)
        require(not any(syzygy(e)), "nonzero obstruction in original equations")
        # Hidden discrepancy t^i E_12. The linearized image is contained in ker B.
        bad = add(e, basis(12, 9))
        require(syzygy(bad) == basis(4, 1), "missed obstruction")
        x[i], w[i], z[i] = block(scale(-1, apply(U, e)))
        require(not any(error(i)), "Newton correction failed")
    for i in range(order):
        require(not any(error(i)), "an earlier equation changed")
    print("elliptic arc through precision", order, "and", order-1,
          "delayed discrepancies detected")


def systems():
    yield "split", splitting()
    for k in (0, 1, 2, 3, 5, 8, 13, 21, 32, 48, 64):
        yield "degree1-"+str(k), doubling(k)


def run(args, reject=False):
    p = subprocess.run(args, text=True, capture_output=True, timeout=60, check=False)
    require(p.returncode == int(reject), (p.returncode, p.stdout, p.stderr))
    info = json.loads(p.stdout)
    if reject:
        require(info["kind"] == "certificate_rejected" and "differs" in info["error"], info)
    else:
        require(info["checked"] is True, info)
    return info


def replay(native, checker, update):
    require(not update or (native and checker), "--update needs the RE2 binary and checker")
    stored = {} if update else json.loads(SAVED.read_text(encoding="utf-8"))
    results = {}
    with tempfile.TemporaryDirectory() as path:
        mat, rhs, cert = (Path(path)/name for name in ("mat.json","rhs.json","cert.json"))
        for label, (data, target, check) in systems():
            b = [str(x) for x in target]
            mat.write_text(compact(data), encoding="utf-8")
            rhs.write_text(compact(b), encoding="utf-8")
            if native:
                run([native,"solve",mat,rhs,"--out",cert])
                rec = json.loads(cert.read_text(encoding="utf-8"))
            else:
                rec = stored[label]
                cert.write_text(compact(rec), encoding="utf-8")
            require(rec["kind"] == "solve", label)
            x = rec["certificate"]["solution"]
            check(verify(data, x, target))
            if checker:
                command = [sys.executable,"-IB",checker,cert,mat,rhs]
                require(run(command)["replay"]["verdict"] == "solution", label)
                bad = json.loads(compact(rec))
                lead = bad["certificate"]["solution"][0]
                lead[1] = str(-Q(lead[1]))
                cert.write_text(compact(bad), encoding="utf-8")
                run(command, True)
            results[label] = rec
            print(label, data["rows"], "rows,", data["columns"], "columns")
    if update:
        SAVED.write_text(compact(results)+"\n", encoding="utf-8", newline="\n")
    else:
        require(results == stored, "local receipts differ")
    if native:
        print(len(results), "RE2 native solves regenerated")
    if checker:
        print(len(results), "independent replays and", len(results), "sign errors rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native",type=Path)
    parser.add_argument("--checker",type=Path)
    parser.add_argument("--update", action="store_true")
    args = parser.parse_args()
    replay(args.native, args.checker, args.update)


if __name__ == "__main__":
    main()
