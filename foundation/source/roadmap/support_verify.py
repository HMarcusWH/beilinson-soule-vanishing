"""Verify the stored bar primitives without calling either solver.

python -X utf8 -IB roadmap/support_verify.py tables.txt certificate.json
Each table line must be accounted for once. A negative-control test doubles
the coefficients of one primitive. The enumeration argument is in SHORT-EXTENSION.md.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")


def check_selector(cert):
    w, b = [list(map(Fraction, cert[name])) for name in ("weight", "block")]
    assert len(b) == len(w) == 4
    for i in range(1, 5):
        assert sum(b[j-1]*j**i for j in range(1, 5)) == int(i == 1)
        assert sum(w[j-1]*sum((-1)**(k-1)*comb(16, j-k)*k**(i-1)
                              for k in range(1, j+1)) for j in range(1, 5)) == int(i == 2)
    assert comb(16, 4) == 1820


def read(v):
    count, rem = divmod(len(v)-1, 20)
    assert count and not rem and v[0] == 0 and all(v[1:21])
    assert all(0 <= z < len(v) and v[z] == z for z in v)
    words, inv, prod = [], {}, {}
    it = iter(v[1:])
    for _ in range(count):
        A = [[next(it) if i != j else 0 for j in range(5)] for i in range(5)]
        words.append(tuple(A[i][i+1] for i in range(4)))
        for i in range(5):
            for j in range(5):
                assert inv.setdefault(A[i][j], A[j][i]) == A[j][i]
                for k in range(5):
                    a, b, c = A[i][j], A[j][k], A[i][k]
                    assert prod.setdefault((a, b), c) == c
    assert len(set(words)) == count and all(all(w) for w in words)
    # If ((x a) a) a=x in the original table, group cancellation gives
    # a^2=a^{-1}. No group realization or inequality is assumed.
    original = prod.copy()
    for a in set(v)-{0}:
        for x in set(v):
            y = x
            for _ in range(3):
                y = original.get((y, a))
            if y == x:
                prod.setdefault((a, a), inv[a])
                prod.setdefault((inv[a], inv[a]), a)
                break
    # Products with no table value can still represent the same
    # positive power. Never identify one of them with a named value.
    if count >= 8:
        for x in sorted(set(sum(words, ()))):
            powers = [0, x]
            for _ in range(2):
                t = original.get((powers[-1], x))
                if not t:
                    break
                powers.append(t)
            if len(powers) != 4:
                continue
            keys = [(powers[i], powers[4-i]) for i in range(1, 4)]
            if all(p not in prod for p in keys):
                for p in keys:
                    prod[p] = (x, x, x, x)
    return words, prod


def extended(v, prod):
    # For unresolved inputs, use associativity, cancellation and inverse
    # identities on the given finite set of names, until stable.
    inv = {a:b for (a,b),c in prod.items() if c == 0}
    p = prod.copy()
    while True:
        old = len(p)
        for (x,y),z in list(p.items()):
            if z not in inv:
                continue
            p.setdefault((z,inv[y]),x)
            p.setdefault((inv[x],z),y)
            for u in inv:
                yu = p.get((y,u))
                if yu in inv and (z,u) in p:
                    p.setdefault((x,yu),p[z,u])
        if len(p)==old:
            return p


def check(v, terms, words, prod):
    out = Counter()
    seen = set()
    for term, c in terms:
        a, b, d, e, f = term
        assert tuple(term) not in seen and all(x in v and x for x in term)
        seen.add(tuple(term))
        c = Fraction(c)
        assert c
        def mul(x, y):
            return prod.get((x, y), (x, y))
        # Written out to avoid reliance on a deletion-index convention
        # shared with the generator.
        out[b, d, e, f] += c
        out[mul(a, b), d, e, f] -= c
        out[a, mul(b, d), e, f] += c
        out[a, b, mul(d, e), f] -= c
        out[a, b, d, mul(e, f)] += c
        out[a, b, d, e] -= c
    assert out[words[0]] == 1
    assert not [k for k, c in out.items() if c and all(k) and k not in words]


def primitive(v, terms):
    words, prod = read(v)
    try:
        check(v, terms, words, prod)
    except AssertionError:
        if len(words) < 8:
            raise
        check(v, terms, words, extended(v, prod))


def run(path, witness):
    cert = json.loads(witness.read_text(encoding="utf-8"))
    tables = [tuple(map(int, row.split())) for row in path.read_text().splitlines()]
    assert tables and len(set(tables)) == len(tables)
    assert sha256(b"".join(bytes(t) for t in tables)).hexdigest() == cert["sha256"]
    check_selector(cert)
    dist = Counter()
    for v, (u, terms) in zip(tables, cert["systems"], strict=True):
        assert v == tuple(u)
        primitive(v, terms)
        dist[(len(v)-1)//20, len(terms)] += 1
    v, terms = cert["systems"][0]
    try:
        primitive(v, [[t, str(2*Fraction(c))] for t, c in terms])
    except AssertionError:
        pass
    else:
        raise AssertionError("incorrect root coefficient was accepted")
    for n in sorted(set(k for k, c in dist)):
        d = {c: v for (k, c), v in sorted(dist.items()) if k == n}
        print(n, sum(d.values()), max(d), d)
    print("verified", len(tables), "selector and negative control ok")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("tables", type=Path)
    p.add_argument("witness", type=Path)
    opts = p.parse_args()
    run(opts.tables, opts.witness)
