"""Independent-row cost of an amplified rational system.

Rows represent [A | -u | v]. Given a solution with the last coefficients
1 and M, a cost product strictly below M forces both u and v into im A.
Run without options for exact positive and negative checks.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm, prod
from pathlib import Path
import hashlib
import json
import zipfile

SOURCE = Path(__file__).with_name("amplification")/"Frobenius-verification.zip"


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def primitive(row):
    q = list(map(Q, row))
    scale = lcm(*(x.denominator for x in q))
    ints = [int(x*scale) for x in q]
    g = gcd(*ints) or 1
    return tuple(x//g for x in ints)


def height(row):
    # The v column stays in the rank test and the content calculation.
    w = row[:-1]
    return max(1, sum(x for x in w if x > 0), sum(-x for x in w if x < 0))


def insert(basis, x):
    x = list(map(Q,x))
    for j in sorted(basis):
        if x[j]:
            x = [u-x[j]*v for u,v in zip(x,basis[j])]
    j = next((i for i,v in enumerate(x) if v),None)
    if j is None:
        return False
    basis[j] = [v/x[j] for v in x]
    return True


def select(rows):
    reduced = {}
    chosen = []
    cost = 1
    for i in sorted(range(len(rows)), key=lambda i:height(rows[i])):
        if insert(reduced, rows[i]):
            chosen.append(i)
            cost *= height(rows[i])
    return cost, chosen


def price(rows, signs):
    """Minimize the product for one choice of auxiliary column signs."""
    check(all(abs(t) == 1 for t in signs), "invalid sign")
    check(all(len(x) == len(signs)+2 for x in rows), "column count")
    signs = (*signs,1,1)
    normal = [primitive([s*y for s,y in zip(signs,x)]) for x in rows]
    return select(normal)


def solve(a, b):
    """Return one rational solution or None. Free variables are zero."""
    check(len(a) == len(b), "row count")
    n = len(a[0])
    basis = {}
    for row,y in zip(a,b):
        insert(basis, [*row,y])
    if n in basis:
        return None
    x = [Q(0)]*n
    for j in sorted(basis,reverse=True):
        row = basis[j]
        x[j] = row[-1]-sum(r*t for r,t in zip(row[:-1],x))
    check(all(sum(q*t for q,t in zip(row,x)) == y for row,y in zip(a,b)), "solve")
    return x


def test(rows, m, signs):
    """Check all rows before pricing, then try the two separate targets."""
    check(type(m) is int and m > 1, "invalid multiplier")
    a = [r[:-2] for r in rows]
    u = [-r[-2] for r in rows]
    v = [r[-1] for r in rows]
    z = solve(a,[s-m*t for s,t in zip(u,v)])
    check(z is not None, "infeasible amplified equation")
    cost, basis = price(rows, signs)
    sv = solve(a,v)
    su = solve(a,u)
    check((su is None) == (sv is None), "span mismatch")
    check(cost >= m or sv is not None, "false recovery")
    return cost,basis,su,sv


def planted(data):
    def read(label):
        return json.loads(data.read("certificates/"+label+".json"))
    a = read("amplified-matrix")
    check(a == read("recovered-matrix"), "different columns")
    u = list(map(Q, read("amplified-rhs")))
    v = list(map(Q, read("recovered-rhs")))
    m = json.loads(data.read("results.json"))["degree_four"]["M"]
    rows = [[0]*a["columns"]+[-x-m*y,y] for x,y in zip(u,v)]
    check(len(rows) == a["rows"], "planted dimensions")
    for i,j,x in a["entries"]:
        rows[i][j] += Q(x)
    cost, sel, signs = min((*price(rows,s),s) for s in product((1,-1), repeat=a["columns"]))
    k,b,su,sv = test(rows,m,signs)
    check(k == cost and b == sel and k < m, "strict saving")
    check(su == [16,-1,0,0] and sv == [0,0,16,-1], "recovery")
    # Verify the greedy optimum independently on one representative of
    # every primitive row up to an overall sign, at the selected signs.
    distinct = set()
    for row in rows:
        w = primitive([s*y for s,y in zip((*signs,1,1), row)])
        distinct.add(min(w,tuple(-x for x in w)))
    candidates = []
    for group in combinations(sorted(distinct),len(sel)):
        basis = {}
        if all(insert(basis,w) for w in group):
            candidates.append(prod(height(w) for w in group))
    check(candidates and min(candidates) == k, "basis cross-check")
    print("planted",len(rows),"rows, rank",len(sel),"price product",cost,
          "multiplier",m,"both recovered")
    try:
        test(rows+[[0]*a["columns"]+[0,1]],m,signs)
    except ValueError as exc:
        check(str(exc) == "infeasible amplified equation",str(exc))
    else:
        raise ValueError("unmatched row accepted")


def negative():
    for k in range(1,33):
        # A_j = e_(j+1) - 2*e_j, u=e_k, v=e_0. All rows are independent.
        rows = [[int(i==j+1)-2*int(i==j) for j in range(k)]
                + [-int(i==k),int(i==0)] for i in range(k+1)]
        m = 2**k
        cost,b,su,sv = test(rows,m,[1]*k)
        check(cost==m and len(b)==k+1 and su is None and sv is None,"sharp negative case")
        check(price([[Q((-1)**i*(i+5), i+1)*x for x in row] for i,row in enumerate(rows)],
                    [1]*k)[0] == m, "primitive normalization")
    print("32 binary telescopes attained equality, no false recoveries")


def main():
    check(hashlib.sha256(SOURCE.read_bytes()).hexdigest() ==
          "462d507bfddb4f0e38fba04c3b149c1c102a33fd08686f95debfd86e00da9fc4","source digest")
    with zipfile.ZipFile(SOURCE) as data:
        planted(data)
    negative()


if __name__ == "__main__":
    main()
