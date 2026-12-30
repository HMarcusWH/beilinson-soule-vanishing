"""Signed row and function checks for REFLECTION.md.

python -X utf8 -IB roadmap/reflection.py --engine ../RE2-alpha11

A check over the reduction of the five-pencil control. The calculation
verifies the function identities at test points and the full signed
incidence equations. It does not infer a general statement from the sample.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import runpy
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

sys.path.insert(0, str(Path(__file__).parent.resolve()))
import mixed_curve as E
from mixed_curve import add, sub, total, inv, P

C = ((0, 1, 2), (1, 2, 0), (2, 0, 1))


def pt(i):
    y = E.sqrt(i**3-i+1)
    return (i, y) if y else None


SAMPLE = [pt(i) for i in range(500, 700) if pt(i)][:14]
assert len(SAMPLE) == 14


def h2(p, x):
    return x[0] if p == E.O else E.h(p, x)


def degree2(p, a, b, d):
    u, v, w = [h2(p, t) for t in (a, b, d)]
    assert len({u, v, w}) == 3
    k = (w-v)*inv(w-u) % P

    def f(t):
        r = h2(p, t)
        return k*(r-u)*inv(r-v) % P

    return f


def fun3(m, z, p, a):
    def line(pair):
        u, v = E.section(m, pair)
        return lambda t: (E.h(m, t)-u*t[0]-v) % P

    f, g = line(z), line(p)
    j = g(a)*inv(f(a)) % P
    return lambda t: j*f(t)*inv(g(t)) % P


def ratio(a, b):
    return a*inv(b) % P


def cross(v):
    # A None is infinity. Homogeneous determinants are taken in order.
    def det(x, y):
        return 1 if x is None else -1 if y is None else x-y
    a, b, c, d = v
    return ratio(det(d, b)*det(c, a), det(d, a)*det(c, b))


def omit(a, j):
    return a[:j]+a[j+1:]


def edge(X, m, n):
    p, q, r = map(total, X)
    u, v = sub(n, r), sub(m, r)
    A = degree2(p, v, u, X[0][0])
    B = degree2(q, v, u, X[1][0])
    fm = fun3(m, X[0], X[1], v)
    fn = fun3(n, X[0], X[1], u)
    rows = []
    for i, j, _ in C:
        a, b = total(X[i]), total(X[j])
        rows.append(degree2(a, sub(n, b), sub(m, b), X[i][0]))
    for t in SAMPLE:
        a, b = A(t), B(t)
        L = [0, None, 1, a, b]
        assert len(set(L)) == 5
        raw = [cross(omit(L, i)) for i in range(5)]
        assert raw == [inv(fm(t)), inv(fn(t)), inv(rows[2](t)), rows[1](t), inv(rows[0](t))]
        for col, h in zip(X, rows, strict=True):
            assert h(t) == h(sub(total(col), t))


def unitary(f, p, t):
    x, y = f(t), f(sub(p, t))
    assert len({None, 0, 1, x, y}) == 5
    a, b = ratio(x, y), ratio(1-x, 1-y)
    L = [None, 0, 1, x, y]
    assert [cross(omit(L, i)) for i in range(5)] == [
        ratio(a, b), inv(b), inv(a), y, x]
    return a, b, ratio(b, a), x


def cancel(r, k, v):
    if v:
        r[k] += v
        if not r[k]:
            del r[k]


def alt(r, key, v):
    k, x = key
    assert x not in (0, 1)
    y = inv(x)
    cancel(r, (k, min(x, y)), v*((x < y)-(x > y)))

def companion(a):
    marks = [(row[0], y) for row, y in zip(E.ROOTS, E.VALUES, strict=True)]
    X = []
    for x, y in marks:
        b = (y-a*x) % P
        u = (x-a*a) % P
        v = (u*x-1-2*a*b) % P
        d = E.sqrt(u*u-4*v)
        if not d:
            return None
        pair = tuple(((e-u)*inv(2) % P, (a*(e-u)*inv(2)+b) % P) for e in (d, -d))
        assert total(pair) == E.neg((x, y))
        X.append(pair)
    X = tuple(X)
    assert E.pencil(E.O, E.complete(X, E.O))
    M = total(map(total, X))
    m = sub(M, total(X[3]))
    V = E.residual(m, E.complete(X[:3], m), marks[3])
    if V is None:
        return None
    t = (131, 470250014)
    Y = E.config(X+(V,), M, t)
    return None if Y is None else E.atlas(X+(V,), M, Y, t)


def project(X, m, n):
    # Sort over all signed presentations *after* taking the differences.
    reps = {}
    weights = tuple(map(total, X))
    for i, j, k in permutations(range(3)):
        for end in (1, -1):
            for invsign in (1, -1):
                sign = (1 if (i, j, k) in C else -1)*end*invsign
                d = sub(m, n) if end == 1 else sub(n, m)
                a = (sub(weights[i], weights[k]), sub(weights[j], weights[k]), d)
                lab = tuple(map(E.neg, a)) if invsign < 0 else a
                if reps.setdefault(lab, sign) != sign:
                    return {}
    key = min(reps)
    return {key: reps[key]}


def columns(tables):
    allcols = []
    for s, (M, pairs) in tables.items():
        if not E.even(s):
            continue
        block = []
        for u, v in combinations(range(5), 2):
            X = tuple(pairs[i] for i in range(5) if i not in (u, v))
            m = sub(M, total(pairs[u]))
            n = sub(M, total(pairs[v]))
            edge(X, m, n)
            rho, boundary = Counter(), Counter()
            for i, j, k in C:
                p = total(X[i])
                a = fun3(m, X[j], X[k], SAMPLE[-1])
                b = fun3(n, X[j], X[k], SAMPLE[-1])
                for e, t in enumerate(SAMPLE[:-1]):
                    am, bm, cm, fm = unitary(a, p, t)
                    an, bn, cn, fn = unitary(b, p, t)
                    assert am == an
                    # Keep f and its quotient rows separate, even if they agree at t.
                    # R's ordinary row stays fixed when reflecting the other entry.
                    for g, sign in ((fm, 2), (fn, -2)):
                        alt(boundary, ((e, (-2, -2)), g), sign)
                    for g, sign in ((am, -1), (an, 1), (bm, 1), (bn, -1), (cm, -1), (cn, 1)):
                        alt(boundary, ((e, p), g), sign)
                U, V = X[j], X[k]
                sign = (U < V)-(U > V)
                for d, c in ((m, 1), (n, -1)):
                    cancel(rho, (min(U, V), max(U, V), d), c*sign)
            block.append((rho, boundary, (-1)**(u+v-1), project(X, m, n), (X, m, n)))
        assert len(block) == 10
        allcols.extend(block)
    return allcols


def solve(rank):
    atlas = E.example()
    mate = companion(595)
    for mask, (a, pairs) in mate.items():
        b, others = atlas[mask]
        assert a == b and tuple(map(total, pairs)) == tuple(map(total, others))
        assert not set().union(*pairs).intersection(set().union(*others))
    entries = columns(atlas)+columns(mate)
    assert len(entries) == 320 and all(c[3] for c in entries)
    assert [c[3] for c in entries[:160]] == [c[3] for c in entries[160:]]
    for i in range(0, len(entries), 10):
        for r in (0, 1):
            t = Counter()
            for column in entries[i:i+10]:
                for j, a in column[r].items():
                    cancel(t, j, column[2]*a)
            assert not t
            assert entries[i][r]
            # Changing just one sign leaves an exterior row.
            bad = Counter()
            for u, col in enumerate(entries[i:i+10]):
                for j, a in col[r].items():
                    cancel(bad, j, (-1 if u == 0 else 1)*col[2]*a)
            assert bad and all(bad[j] == -2*entries[i][2]*entries[i][r][j] for j in bad)
    # Each switch occurs twice, once from each of two pentads.
    # Check actual pairs and reversed ends before removing repetitions.
    reduced = []
    for side in (entries[:160], entries[160:]):
        pairs = {}
        for col in side:
            pairs.setdefault(next(iter(col[3])), []).append(col)
        assert len(pairs) == 80
        for first, last in pairs.values():
            X, m, n = first[4]
            assert last[4] == (X, n, m)
            for i in (0, 1, 3):
                assert first[i] == {k: -v for k, v in last[i].items()}
            reduced.append(first)
    entries = reduced
    rows, values = (sorted({j for c in entries for j in c[r]}) for r in (0, 1))
    a = [{j: c[0][key] for j, c in enumerate(entries) if c[0][key]} for key in rows]
    b = [{j: c[1][key] for j, c in enumerate(entries) if c[1][key]} for key in values]
    labels = sorted({j for c in entries for j in c[3]})
    d = [{j: c[3][key] for j, c in enumerate(entries) if key in c[3]} for key in labels]
    r = tuple(rank(m) for m in (a, b, a+b, d, d+a, d+b))
    assert r == (130, 130, 130, 80, 145, 145)
    print("switches", len(entries), "samples", len(SAMPLE), "marked rows", len(a),
          "evaluation rows", len(b), "ranks", r)
    print("all 32 signed boundaries vanish in the first two arrays, joint nullity", len(entries)-r[4])


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--engine", type=Path, default=Path("../RE2-alpha11"))
    opt = arg.parse_args()
    engine = runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))["engine"]
    solve(engine(opt.engine)["rank"])
