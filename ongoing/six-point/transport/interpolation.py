"""Exact checks for the stationary-row identity and overlap determinant.

The chain computations use formal ordered vertices and keep all rows after
removing stationary coordinates. Only the interpolation examples use a field
of positive characteristic. RE2 solves the rational staircase equations.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
import json
from math import comb
from pathlib import Path
import subprocess
import sys
import tempfile

SAVED = Path(__file__).with_name("interpolation.json")


def compact(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def determinant(a):
    """Integer Bareiss elimination."""
    a = [list(row) for row in a]
    n = len(a)
    denominator, sign = 1, 1
    for j in range(n-1):
        if not a[j][j]:
            pivot = next((i for i in range(j+1, n) if a[i][j]), None)
            if pivot is None:
                return 0
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        for i in range(j+1, n):
            for k in range(j+1, n):
                x = a[i][k]*a[j][j] - a[i][j]*a[j][k]
                require(x % denominator == 0, "nonintegral elimination")
                a[i][k] = x // denominator
        denominator = a[j][j]
    return sign*a[-1][-1] if n else 1


def gram():
    trials = 0
    for b in range(3, 10):
        D = [1, b]
        for j in range(2, 15):
            D.append(b*D[-1]-D[-2])
            row = [[b if x == y else int(abs(x-y) == 1) for y in range(j)] for x in range(j)]
            require(determinant(row) == D[-1], "path determinant")
        for a in range(1, b+1):
            # Two diagonal entries set to b. Every allowed signed
            # off-diagonal entry is tried, including nonadjacent pairs.
            for x, y, z in product(range(1-b, b), repeat=3):
                if (bool(x)+bool(y)+bool(z) < 2 or x*x >= a*b or y*y >= a*b):
                    continue
                m = [[a, x, y], [x, b, z], [y, z, b]]
                delta = determinant(m)
                if delta <= 0:
                    continue
                require(delta <= D[3], "connected graph")
                minors = (b*b-z*z, a*b-y*y, a*b-x*x)
                require(min(minors)*D[3] >= delta*D[2], "inverse diagonal")
                trials += 1
        require(b**3 > D[3], "disconnecting the columns must break the bound")
    print(trials, "connected Gram tests and 91 sharp paths")


def bracket(u, v, p):
    return (u[0]*v[1]-u[1]*v[0]) % p


def evalmat(vs, p, omit=False):
    a = []
    for i, u in enumerate(vs):
        v = 1
        for j, t in enumerate(vs):
            if i != j:
                v = v*bracket(u, t, p) % p
        inv = 1 if omit else pow(v, -1, p)
        a.append([inv * u[0]**(len(vs)-1-l) * u[1]**l % p for l in range(len(vs))])
    return a


def times(a, b, p):
    return [[sum(x*y for x,y in zip(row, col)) % p for col in zip(*b)] for row in a]


def fixed_part(vs, active, p):
    """Matrix of multiplication by the fixed linear factors."""
    k = len(active)
    a = [1]
    for j, (u, v) in enumerate(vs):
        if j not in active:
            a = [(x*v-y*u) % p for x, y in zip(a+[0],[0]+a)]
    return [[a[i-j] if 0 <= i-j < len(a) else 0 for j in range(k)]
            for i in range(len(vs))]


def identity(vs, p):
    n = len(vs)
    M = evalmat(vs, p)
    inverse = [list(col) for col in zip(*([x[0] for x in fixed_part(vs, [j], p)]
                                           for j in range(n)))]
    require(times(M, inverse, p) == [[int(i==j) for j in range(n)] for i in range(n)],
            "interpolation basis")
    count, broken = 0, 0
    for k in range(1, n+1):
        for I in combinations(range(n), k):
            C = fixed_part(vs, I, p)
            target = evalmat([vs[j] for j in I], p)
            want = [target[I.index(i)] if i in I else [0]*k for i in range(n)]
            require(times(M, C, p) == want, "stationary row")
            wrong = times(evalmat(vs, p, True), C, p)
            naive = evalmat([vs[j] for j in I], p, True)
            broken += [wrong[i] for i in I] != naive
            count += 1
    return count, broken


def finite_checks():
    count = broken = moves = 0
    for p in (2, 3, 5, 7, 11, 17):
        for n in range(1, min(p+1, 8)+1):
            base = [(1,i) for i in range(n-1)] + [(0,1)]
            for a in range(3):
                # det [[1,a],[a+1,1+a(a+1)]] = 1
                vs = [((u+(a+1)*v) % p, (a*u+(1+a*(a+1))*v) % p) for u, v in base]
                c, b = identity(vs, p)
                count += c
                broken += b
    require(broken > 0, "unweighted negative control missed")
    p = 1009
    for n in range(1, 11):
        # Distinct projective lines for every choice and every position.
        # Vectors are chosen in order, discarding mixed collisions.
        chosen = []
        for i in range(n):
            for a in range(i+1, p):
                can = [((1+a*t*t) % p, (t+a*(1+t**3)) % p) for t in range(6)]
                if all(bracket(x,y,p) for x in can for h in chosen for y in h):
                    chosen.append(can)
                    break
            else:
                raise ValueError("ran out of rows")
        pool = chosen
        for j in range(6):
            vs = [pool[i][(j+2*i)%6] for i in range(n)]
            a = j+2
            moved = [((x+y) % p, (a*x+(a+1)*y) % p) for x, y in vs]
            # Compute the symmetric power independently by binomial expansion.
            S = [[sum(comb(n-1-k,r)*comb(k,l-r)*a**(k-l+r)*(a+1)**(l-r)
                      for r in range(max(0,l-k), min(l,n-1-k)+1)) % p
                  for k in range(n)] for l in range(n)]
            require(times(evalmat(vs, p), S, p) == evalmat(moved,p), "right translation")
            moves += 1
            if j < 2:
                c, b = identity(vs,p)
                count += c
                broken += b
    print(count, "stationary-row restrictions,", moves, "right actions,",
          broken, "unweighted failures")


def stairs(vertices, k):
    d = len(vertices)-1
    for word in product(range(k), repeat=d):
        if len(set(word)) != k:
            continue
        indices = [sum(w<i for w in word) for i in range(k)]
        chain = [tuple(vertices[j] for j in indices)]
        for col in word:
            indices[col] += 1
            chain.append(tuple(vertices[j] for j in indices))
        inv = sum(u>v for j,u in enumerate(word) for v in word[j+1:])
        yield (-1)**inv, tuple(chain)


def quotient_key(simplex):
    # A row index with the same position throughout stands for a stationary
    # covector. Keep the actual active indices, even after a face deletion.
    return tuple((i, col) for i, col in enumerate(zip(*simplex)) if len(set(col)) > 1)


def bd(simplex):
    ret = Counter()
    for i in range(len(simplex)):
        key = quotient_key(simplex[:i]+simplex[i+1:])
        if len(key) > 1:
            ret[key] += (-1)**i
    return {i:v for i,v in ret.items() if v}


def staircase_equation(d, k):
    # A planted degree-d boundary. The columns come from the parent (d+1)-simplex.
    vertices = tuple(range(d+2))
    target = Counter()
    for i in vertices:
        for sign, simplex in stairs(vertices[:i]+vertices[i+1:], k):
            target[quotient_key(simplex)] += (-1)**i * sign
    target = {i:v for i,v in target.items() if v}
    cols = []
    signs = []
    lhs = Counter()
    for sign, simplex in stairs(vertices,k):
        col = bd(simplex)
        cols.append(col)
        signs.append(sign)
        for i,v in col.items():
            lhs[i] += v*sign
    require({i:v for i,v in lhs.items() if v} == target, "chain identity")
    if k <= d:
        require(bool(target), "zero test")
    lhs.subtract({i:2*v*signs[0] for i,v in cols[0].items()})
    require({i:v for i,v in lhs.items() if v} != target, "sign change not detected")
    keys = sorted(set(target).union(*cols))
    rows = {r:i for i,r in enumerate(keys)}
    data = {"format":"encabulator/sparse-matrix-v1",
            "rows":len(keys), "columns":len(cols),
            "entries":sorted([rows[r],j,str(v)] for j,col in enumerate(cols)
                             for r,v in col.items())}
    return data, [str(target.get(r,0)) for r in keys], signs


def parity():
    total = 0
    for h in product(range(1,7), repeat=3):
        lengths = [1+sum(a*b for a,b in zip(h, mask)) for mask in product((0,1), repeat=3)]
        signs = [(-1)**(3-sum(m)) for m in product((0,1), repeat=3)]
        val = sum(s*comb(n+1,3) for s,n in zip(signs,lengths))
        require(val == h[0]*h[1]*h[2], "multiplier")
        for k in range(1,5):
            coefficient = sum(s*comb(n,k) for s,n in zip(signs,lengths))
            expect = sum(comb(1,i)*comb(h[0],j)*comb(h[1],l)*comb(h[2],m)
                         for i in (0,1) for j,l,m in product(range(1,k+1),repeat=3)
                         if i+j+l+m == k)
            require(coefficient == expect, (h,k))
            total += 1
    require(len(list(stairs(tuple(range(5)), 3))) == 36, "three-row count")
    print(total, "mixed differences, 36 diagrams per four-simplex for each triple")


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
        for d,k in [(3,2),(3,3),(4,2),(4,3),(4,4),(5,2)]:
            label = f"d{d}-k{k}"
            data,b,signs = staircase_equation(d,k)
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
        require(results == stored, "staircase receipts differ")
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
    gram()
    finite_checks()
    parity()
    replay(args.native, args.checker, args.update)


if __name__ == "__main__":
    main()
