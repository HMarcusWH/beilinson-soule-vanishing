"""Verify the stored one-prime operators using the quotient normalizer.

No SymPy, solver routines, precomputed neighbor lists or matrix inverses.
Run with python -IB tools/verify_hecke.py from a clean checkout.
"""
from fractions import Fraction
from pathlib import Path
import csv
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
PACKET = ROOT/"contributions"/"one-prime"
TABLE = ROOT/"checks"/"2026-12-30-enlargement"/"one-prime-cases.csv"
sys.path.insert(0, str(PACKET))
from quotient import Quot


def require(condition, label):
    if not condition:
        raise ValueError(label)


def determinant(rows):
    a = [list(map(Fraction, row)) for row in rows]
    det = Fraction(1)
    for i in range(len(a)):
        if not a[i][i]:
            pivot = next((j for j in range(i+1, len(a)) if a[j][i]), None)
            if pivot is None:
                return Fraction(0)
            a[i], a[pivot] = a[pivot], a[i]
            det = -det
        det *= a[i][i]
        for j in range(i+1, len(a)):
            c = a[j][i] / a[i][i]
            a[j] = [x-c*y for x, y in zip(a[j], a[i], strict=True)]
    return det


def test(d, row):
    q = d["q"]
    rank = int(row["dimension"])
    require(q == int(row["q"]), "wrong case")
    X = Quot(q, tuple(range(4)))
    Y = Quot(q, tuple(range(5)))
    basis, pre, H = d["basis"], d["old_preimage"], d["primitive"]
    num, den, scale = d["T_numerator"], d["T_denominator"], d["denominator"]
    require(den > 0 and scale == int(row["denominator"]) > 0, "denominators")
    require(len(num) == rank and len(pre) == len(basis) == len(d["old_cells"])
            and len(H) == len(d["new_cells"]), "sizes")
    for mat in (basis, pre, H, num):
        require(all(len(v) == rank and all(type(x) is int for x in v) for v in mat),
                "matrix shape or entry")
    require(len(d["control_errors"]) == 5 and all(
        n == int(row["deleted_"+str(i)]) > 0 for i, n in enumerate(d["control_errors"])
    ), "control counts")
    cells = [(n, tuple(t)) for n, t in d["old_cells"]]
    where = {c: i for i, c in enumerate(cells)}
    require(len(where) == len(cells), "old indexing")
    zero = [0]*rank
    idx = range(rank)

    def old(matrix, n, t):
        if n >= 4:
            return zero
        return matrix[where[X.norm(n, t[:4])]]

    def multiply(v):
        return [sum(v[i]*num[i][j] for i in idx) for j in idx]

    # Sum on all q+1 lines over the added place. The other end of the
    # marked five-cell is normalized by Lagrange interpolation in quotient.py.
    crossings = 0
    for (n, t), b, p in zip(cells, basis, pre, strict=True):
        if n >= 3:
            require(b == p == zero, "old cusp")
        adjacent = [Y.other((n, t+(a,)), 4) for a in range(q+1)]
        crossings += sum(m >= 4 for m, _ in adjacent)

        def neighbors(mat):
            return list(map(sum, zip(*(old(mat, *c) for c in adjacent), strict=True)))

        require(multiply(b) == [den*x for x in neighbors(basis)], "neighbor matrix")
        require([(q+1)*p[i]-v for i, v in enumerate(neighbors(pre))]
                == [scale*x for x in b], "preimage on cells")
    # Finish checking the operator before testing the recorded matrix inverse.
    for b, p in zip(basis, pre, strict=True):
        require([(q+1)*den*p[i]-v for i, v in enumerate(multiply(p))]
                == [den*scale*x for x in b], "preimage on basis")
    require(crossings > 0, "missing cusp crossings")
    end = [[Fraction((q+1)*(i == j)) - Fraction(num[i][j], den)
            for j in idx] for i in idx]
    require(determinant(end) == d["det"] == int(row["determinant"]) != 0,
            "end determinant")
    for (n, t), h in zip(d["new_cells"], H, strict=True):
        if n >= 4:
            require(h == zero, "new cusp")
        source = old(pre, n, tuple(t))
        target = old(pre, *Y.other((n, tuple(t)), 4))
        require([target[i]-source[i] for i in idx] == h, "primitive difference")
    print("q", q, "rank", rank, "det", d["det"], "old rows", len(basis),
          "cusp crossings", crossings, "signed differences", len(H))
    Quot.norm.cache_clear()


def main():
    with TABLE.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream))
    require([(int(r["q"]), int(r["dimension"])) for r in rows] == [
        (5, 1), (7, 2), (11, 3), (13, 4), (17, 4),
        (19, 5), (23, 6), (29, 7), (31, 8)
    ], "case table")
    for row in rows:
        data = (PACKET/("q"+row["q"]+".json")).read_bytes()
        require(hashlib.sha256(data).hexdigest() == row["sha256"], "case digest")
        d = json.loads(data)
        test(d, row)
        # A wrong operator does not change the stored primitive or its
        # boundary. The independent neighbor check must nevertheless fail.
        d["T_numerator"][0][0] += 1
        try:
            test(d, row)
        except ValueError as err:
            require(str(err) == "neighbor matrix", "wrong reason for rejection")
        else:
            raise ValueError("damaged neighbor matrix accepted")
        Quot.norm.cache_clear()
    print("PASS 40 basis directions and all nine altered matrices rejected")


if __name__ == "__main__":
    main()
