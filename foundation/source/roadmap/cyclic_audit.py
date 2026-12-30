"""Audit CYCLIC-QUARTICS sections 2-5 via characters and another prime.

python -X utf8 -IB roadmap/cyclic_audit.py --full --engine ../Riemann-Encabulator-2
Quick mode omits --full and checks only through degree nine.  This file
does not modify the original rank script. The character computation is
independent of its monomial enumeration. The new lower bounds reuse the
operators, with a different seed, prime, embedding and elimination code.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import isqrt
from pathlib import Path
from random import Random
import runpy

from flint import nmod_mat

if not __debug__:
    raise RuntimeError("Enable assertions")

Q = runpy.run_path(str(Path(__file__).with_name("cyclic_quartics.py")))
P = 2017
assert all(P % i for i in range(2, isqrt(P)+1))
Z = max(i for i in range(P) if (i*i+i+1) % P == 0)


@cache
def complete(cycles, n):
    # Coefficients of product 1/(1-X_i t^cycles_i) modulo X_i^3=1.
    if not cycles:
        return {(): 1} if n == 0 else {}
    out = Counter()
    for j in range(n//cycles[0]+1):
        for v, c in complete(cycles[1:], n-cycles[0]*j).items():
            out[(j % 3,)+v] += c
    return dict(out)


def times(f, g):
    out = Counter()
    for v, a in f.items():
        for w, b in g.items():
            out[tuple((x+y) % 3 for x, y in zip(v, w, strict=True))] += a*b
    return dict(out)


@cache
def character(weight, cycles):
    # Jacobi-Trudi determinant, specialized at the eigenvalues of
    # a monomial transformation with the indicated surviving cycles.
    out = Counter()
    for s in permutations(range(3)):
        sign = (-1)**sum(s[i] > s[j] for i, j in combinations(range(3), 2))
        v = {(0,)*len(cycles): sign}
        for i in range(3):
            v = times(v, complete(cycles, weight[i]-i+s[i]))
        out.update(v)
    return {k: v for k, v in out.items() if v}


def signed_count(la, mu):
    total = 0
    for cycles, multiplicity in (((1, 1, 1), 1), ((1, 2), -3), ((3,), 2)):
        n = len(cycles)
        for k in range(n+1):
            for kept in combinations(cycles, k):
                a, b = character(la, kept), character(mu, kept)
                total += multiplicity*(-1)**(n-k)*sum(c*b.get(v, 0) for v, c in a.items())
    ans, rem = divmod(total, 6)
    assert rem == 0 and ans >= 0
    return ans


def main(args):
    # Isolated runpy module globals. Only the arithmetic backend and
    # rank bounds use these options. There is no file mutation.
    ns = Q["check"].__globals__
    ns.update(P=P, Z=Z, Random=lambda seed: Random(seed+20261229),
              rank=lambda rows: nmod_mat(rows, P).rank())
    limit = 19 if args.full else 9
    all_pairs = nonzero = 0
    for d in range(1, limit+1, 2):
        for la, mu in Q["sectors"](d):
            v = signed_count(la, mu)
            assert v == Q["dimension"](la, mu), (la, mu, v)
            all_pairs += 1
            nonzero += v > 0
    print("character check", all_pairs, nonzero, flush=True)
    stats = Q["check"](args.full, Q["CF"]["SF"]["engine"](args.engine))
    assert sum(v[0] for v in stats.values()) == nonzero
    print("prime", P, "root", Z, "ranks", stats)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true")
    p.add_argument("--engine", type=Path, default=Path("../Riemann-Encabulator-2"))
    main(p.parse_args())
