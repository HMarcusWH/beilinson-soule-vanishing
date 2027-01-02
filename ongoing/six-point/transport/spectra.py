"""Short spectra on monomial matched lists.

An entry (row, exponent) in column i means that e_i goes to
t^exponent e_row over a rational function field in t. All products and
all tests work on the exponents. The RE2 inputs are rational equations
for the deletion marginals of the binary lists, with one column fixed.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
import sys
import tempfile

SAVED = Path(__file__).with_name("spectra.json")


def compact(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def identity(n):
    return [(i, 0) for i in range(n)]


def inverse(a):
    b = [None] * len(a)
    for i, (j, z) in enumerate(a):
        require(0 <= j < len(a) and b[j] is None, "invalid permutation")
        b[j] = (i, -z)
    return b


def mul(a, b):
    require(len(a) == len(b), "sizes")
    return [(a[j][0], a[j][1]+z) for j, z in b]


def equation(left, right, switches):
    d = len(switches)-1
    n = len(switches[0])
    require(len(left) == len(right) == d+1, "list length")
    count = 0
    for i, g in enumerate(switches):
        require(mul(g, inverse(g)) == identity(n), "inverse")
        for j in range(d+1):
            if j == i:
                continue
            residual = mul(mul(left[j], g), inverse(right[j]))
            require(all(z == 0 for _, z in residual), (i, j, "not a permutation"))
            count += n
    return count


def product_witness(switches):
    n = len(switches[0])
    a, back = identity(n), inverse(switches[0])
    for g in switches[1:]:
        a = mul(a, mul(g, back))
    return a


def reflection(d):
    # The i-th switch crosses the i-th edge of the cycle 0,1,...,d,0.
    # Omitting an edge makes all exponents coboundaries on a path.
    n = d+1
    switches, lists = [], []
    for i in range(n):
        g = identity(n)
        j = (i+1) % n
        g[i], g[j] = (j, int(i == d)), (i, -int(i == d))
        switches.append(g)
        lists.append([(k, int(k > i)) for k in range(n)])
    count = equation(lists, lists, switches)
    word = product_witness(switches)
    require(any(i == j and z == -1 for i,(j,z) in enumerate(word)), "reflection witness")
    # Identity choices still work for these identical lists.
    equation(lists, lists, [identity(n)] * n)
    return count


def bits(x, m):
    return tuple((x >> i) & 1 for i in range(m))


def deletion(v, i):
    w = v[:i] + v[i+1:]
    return tuple(a-w[0] for a in w)


def parity_trade(d):
    m = d+1
    full = 2**m-1
    points = list(range(1, full))
    rows = defaultdict(list)
    for x in points:
        for i in range(m):
            rows[i, deletion(bits(x,m), i)].append(x)
    even = [x for x in points if x.bit_count()%2 == 0]
    odd = [x for x in points if x.bit_count()%2 == 1]
    require(len(even) == len(odd) == 2**d-1, "even degree")
    a = {x:i for i,x in enumerate(even)}
    b = {x:i for i,x in enumerate(odd)}
    switches = [[None] * len(odd) for _ in range(m)]
    # Sorted signs give the unique unsigned match. A deleted singleton is
    # matched to its complement, as both become constant after deletion.
    for (i,key), pair in rows.items():
        require(len(pair) == 2 and sum(x in even for x in pair) == 1, (i,key,pair))
        x,y = sorted(pair,key=lambda v:v in odd)
        require(y == x^(1<<i) or (y == 1<<i and x == full^y), (i,x,y))
        j = (i+1)%m
        switches[i][b[y]] = (a[x],bits(y,m)[j]-bits(x,m)[j])
    def matrices(S):
        return [[(j, (x>>i)&1) for j,x in enumerate(S)] for i in range(m)]
    A,B = matrices(even),matrices(odd)
    count = equation(A, B, switches)
    t = product_witness(switches)
    require(t[a[3]] == (a[3], 1), "short nonconstant eigenvalue")
    # Delete one exceptional multiplier. A proper face must now fail.
    bad = [g.copy() for g in switches]
    j,e = bad[0][b[1]]
    require(e == -1, "exceptional entry")
    bad[0][b[1]] = (j,0)
    try:
        equation(A,B,bad)
    except ValueError as ex:
        require("not a permutation" in str(ex), str(ex))
    else:
        raise ValueError("wrong endpoint accepted")
    # Fix column 1 at -1 and solve for all remaining columns.
    pairs = [rows[key] for key in sorted(rows)]
    entries = [[i,j-2,"1"] for i,pair in enumerate(pairs) for j in pair if j != 1]
    data = {"format":"encabulator/sparse-matrix-v1",
            "rows":len(pairs), "columns":len(points)-1, "entries":entries}
    rhs = [str(int(1 in pair)) for pair in pairs]
    signs = [(-1)**x.bit_count() for x in points[1:]]
    require(all(sum(signs[j-2] for j in pair if j != 1) == int(rhs[i])
                for i,pair in enumerate(pairs)), "wrong balance")
    # Connectivity also proves uniqueness after fixing the coefficient.
    seen = {1}
    while True:
        orig = len(seen)
        for pair in pairs:
            if any(j in seen for j in pair):
                seen.update(pair)
        if len(seen) == orig:
            break
    require(len(seen) == len(points), "support disconnected")
    print("degree", d, "rank", len(odd), "checked entries", count,
          "forced exponent +1 on the line indexed by {0,1}")
    return data, rhs, signs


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
    require(not update or native, "--update needs the RE2 binary")
    stored = {} if update else json.loads(SAVED.read_text(encoding="utf-8"))
    results = {}
    with tempfile.TemporaryDirectory() as path:
        mat, rhs, cert = (Path(path)/name for name in ("mat.json","rhs.json","cert.json"))
        for d in (2,4,6,8):
            label = f"binary-{d}"
            data,b,signs = parity_trade(d)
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
            require(x == [[i,str(v)] for i,v in enumerate(signs)], (label, x[:4]))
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
        require(results == stored, "binary receipts differ")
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
    print("matched reflection entries", sum(reflection(d) for d in range(2,33)))
    replay(args.native, args.checker, args.update)


if __name__ == "__main__":
    main()
