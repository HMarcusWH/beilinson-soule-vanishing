"""Signed mixed-pencil control, including every exterior coordinate.

python -X utf8 -IB roadmap/mixed_lifts.py --engine ../Riemann-Encabulator-2
Optional --save FILE writes a deterministic witness.  --replay FILE compares
every entry with fresh reconstruction.  See MIXED-LIFTS.md for the geometry.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")

folder = Path(__file__).parent
C = runpy.run_path(str(folder / "mixed_curve.py"))
CC = runpy.run_path(str(folder / "cubic_circuits.py"))
parity = CC["SF"]["parity"]
add, sub, neg, mul, total = (C[k] for k in ("add", "sub", "neg", "mul", "total"))
I, flip, even, complete = (C[k] for k in ("I", "flip", "even", "complete"))
ODD = tuple(s for s in range(32) if not even(s))
EVEN = tuple(s for s in range(32) if even(s))


def lin(items):
    out = Counter()
    for c, v in items:
        for i, x in v.items():
            out[i] += c*x
    return {i: x for i, x in out.items() if x}


def image(f, v):
    return lin((x, f(i)) for i, x in v.items())


def delete(v):
    for i in range(len(v)):
        yield (-1)**i, v[:i]+v[i+1:]


def signed(rows, M=None):
    """Minimum over all possible origins, both signs and row order."""
    opts = []
    for o in set().union(*rows):
        diffs = tuple(tuple(sub(z, o) for z in r) for r in rows)
        for sign in (1, -1):
            t = (lambda z: z) if sign == 1 else neg
            w = tuple(tuple(sorted(t(z) for z in r)) for r in diffs)
            a = tuple(sorted(w))
            k = a if M is None else (t(sub(M, mul(5, o))), a)
            opts.append((k, parity(w)*sign))
    key, s = min(opts)
    assert (key, -s) not in opts
    return key, s


def universal():
    e = [tuple(int(i == j) for j in range(6)) for i in range(6)]
    start = tuple((x, y, CC["neg"](CC["add"](x, y))) for x, y in zip(e[::2], e[1::2]))
    key, sign = CC["normalize"](start)
    vertices = [key]
    signs = {key: sign}
    for v in vertices:
        for choices in product(range(3), repeat=3):
            dst, s = CC["normalize"](CC["switch"](v, choices))
            if dst not in signs:
                signs[dst] = signs[v]*s
                vertices.append(dst)
            assert signs[dst] == signs[v]*s
    assert len(signs) == 40
    return signs


def orbit(rows, universal_signs):
    # For 3 equal row sums the third point is m-a-b. Translate to
    # zero sum formally. The centered coordinates are 3a-m, 3b-m.
    # After evaluation all nine entries have the same residual coset
    # in the universal lattice. Divide only their differences by three.
    m = total(rows[0])
    pts = sum((r[:2] for r in rows), ())

    def point(v):
        assert sum(v) % 3 == 0
        z = [neg(m) if sum(v) >= 0 else m]*(abs(sum(v))//3)
        for i, c in enumerate(v):
            z.extend([pts[i] if c >= 0 else neg(pts[i])]*abs(c))
        return total(z)

    out = {}
    for v, sign in universal_signs.items():
        w = tuple(tuple(point(z) for z in r) for r in v)
        key, s = signed(w)
        assert out.setdefault(key, sign*s) == sign*s
    assert len(out) == 40
    k, s = signed(rows)
    assert out[k] == s
    return out


def panel_check(raw, engine):
    """Check all signed switch orbits, all deletion rows, and the 16 columns."""
    signs = universal()
    orbit_index, pairs, pi, rows = {}, set(), {}, {}
    samples, coords = {}, {}
    ds = {}
    for t in ODD:
        G = complete(raw[t][1], raw[t][0])
        for i, j in combinations(I, 2):
            r = tuple(G[a] for a in I if a not in (i, j))
            k, s = signed(r)
            assert k not in rows
            rows[k] = len(rows)
            samples[t, i, j] = r
            coords[t, i, j] = rows[k]
            if k not in orbit_index:
                z = orbit(r, signs)
                assert not (set(z) & orbit_index.keys())
                number = len(orbit_index)//40
                orbit_index.update({l: (number, c) for l, c in z.items()})
            name, c = orbit_index[k]
            pi[t, i, j] = (name, c*s)
            d = {("pi", name): c*s}
            for a, pr in delete(r):
                key, u = signed(pr)
                d["d", key] = a*u
                pairs.add(key)
            ds[rows[k]] = d
    assert len(pairs) == 160 and len(orbit_index) == 80*40
    for (t, i, j), r in samples.items():
        u = flip(flip(t, i), j)
        assert pi[t, i, j] == pi[u, i, j]
        delta = sub(raw[t][0], total(a[-1] for a in r))
        assert delta != C["O"]
        assert tuple(a[:2]+(add(a[-1], delta),) for a in r) == samples[u, i, j]

    def facet(t, i):
        # Outer coefficient (-1)^i. Inner sign uses position after deletion.
        return {coords[t, min(i, j), max(i, j)]: (-1)**(i+j-int(j > i))
                for j in I if i != j}

    quartics = {s: lin((1, facet(flip(s, i), i)) for i in I) for s in EVEN}
    assert not lin((1, x) for x in quartics.values())
    original = facet(16, 4)
    bad = lin([(1, quartics[0]), (-2, original)])
    def diag(c):
        return image(ds.__getitem__, c)
    assert len(diag(original)) == 4 and all(k[0] == "pi" for k in diag(original))
    assert len(diag(bad)) == 4 and not diag(quartics[0])
    assert len(quartics[0]) == 20
    # Keep all 160 coordinates even when testing only the original 20.
    cols = list(quartics.values())[1:]
    summary = {}
    for name, inside in [("control", list(quartics[0])), ("panel", list(ds))]:
        a = engine["coverage"](inside, cols, ds)
        assert a["wanted"] == a["covered"] == (1 if name == "control" else 15)
        assert not a["missing"]
        summary[name] = a
    assert engine["_solve"](cols, {i: -a for i, a in quartics[0].items()}) == {
        i: 1 for i in range(15)}
    assert engine["_solve"](cols, bad) is None
    return summary, quartics


def marked(raw, t, i, change=False):
    m, Z = raw[t]
    L = list(Z[:i]+Z[i+1:])
    if change:
        # Change only the first retained row. Keep its second point.
        a, b = L[0]
        L[0] = sub(m, total(L[0])), b
    L = tuple(L)
    p = tuple(map(total, L))
    M = sub(total(p), m)
    assert sub(M, m) not in p
    if not change:
        assert M == raw[flip(t, i)][0]
    return M, L


def B(mark):
    M, L = mark
    m = sub(total(map(total, L)), M)
    g = complete(L, m)
    return lin((a, {k: c}) for a, d in delete(g) for k, c in [signed(d)])


def sharp(mark):
    M, L = mark
    return lin((a, {k: c}) for a, d in delete(L) for k, c in [signed(d, M)])


def certificate(engine, columns, target):
    """Simultaneous rank, primal and transpose tests on identical columns."""
    names = list(columns)
    A = list(columns.values())
    inside = set(target)
    rows = sorted(inside.union(*A))
    full = engine["rank"](A)
    outer = engine["rank"]([{k: v for k, v in a.items() if k not in inside} for a in A])
    x = engine["_solve"](A, target)
    transpose = [{i: a[k] for i, a in enumerate(A+[target]) if k in a} for k in rows]
    y = engine["_solve"](transpose, {len(A): 1})
    assert (x is None) != (y is None)
    stats = dict(columns=len(A), inside=len(inside), outside=len(rows)-len(inside),
                 rank=full, exterior_rank=outer, covered=full-outer)
    if x is None:
        lam = {rows[i]: v for i, v in y.items()}
        assert [sum(lam.get(i, 0)*a for i, a in col.items()) for col in A+[target]] == [0]*len(A)+[1]
        stats["dual"] = [[k, str(v)] for k, v in lam.items()]
    else:
        assert lin((v, A[i]) for i, v in x.items()) == target
        stats["primal"] = {names[i]: str(v) for i, v in x.items()}
    stats["family"] = names
    return stats

def lift_check(raw, engine):
    # A row index is (odd mask t, deleted position i).  Original marking:
    # four residual pairs inherited from t.  Alternative: first row change.
    def mark(t, i, change=False):
        return marked(raw, t, i, change)

    def W(s):
        return {mark(flip(s, i), i): (-1)**i for i in I}

    def L(t):
        return {mark(t, i): (-1)**i for i in I}

    def edge(t, i):
        return {mark(t, i): 1, mark(t, i, True): -1}

    # Check all marked labels for unintended identifications.  A retained
    # row can coincide only on the two prescribed facets of one pentad.
    regular, alternate = Counter(), Counter()
    four = set()
    for t in ODD:
        assert not image(B, L(t))
        for i in I:
            for a, coll in [(False, regular), (True, alternate)]:
                M, Z = mark(t, i, a)
                k, _ = signed(Z, M)
                assert k not in four
                four.add(k)
                coll.update(sharp((M, Z)).keys())
    assert len(regular) == 160 and set(regular.values()) == {2}
    assert not (regular.keys() & alternate.keys())
    assert len(alternate) == 320 and set(alternate.values()) == {1}
    for s in EVEN:
        assert not image(sharp, W(s))

    singles = [t for t in ODD if t.bit_count() == 1]
    cones = [(t, i) for t in singles for i in I if flip(t, i)]
    f = {mark(t, i, True): (-1)**i for t, i in cones}
    assert len(f) == 20
    b = image(B, f)
    assert b == lin([(-1, image(B, W(0)))]) and len(b) == 20
    target = lin([(-1, image(sharp, f))])
    assert len(target) == 80
    changes = {f"C{t}.{i}": edge(t, i) for t in ODD for i in I if flip(t, i)}
    vertical = {f"L{t}": L(t) for t in ODD if t.bit_count() == 3}
    narrow = {**changes, **vertical}
    without = {**narrow, "L31": L(31)}
    restored = {**without, **{f"L{t}": L(t) for t in singles}}
    assert not (set(W(0)) & set().union(*without.values()))
    assert all(not image(B, x) for x in restored.values())
    A = {k: image(sharp, v) for k, v in restored.items()}
    runs = {label: certificate(engine, {k: A[k] for k in family}, target)
            for label, family in (("omitted_top", narrow), ("held_out", without),
                                  ("restored", restored))}
    assert "dual" in runs["omitted_top"]
    # A shorter separator. In the orientation of Marked.lean the two
    # comparisons read H(1,1)-H(7,2) and H(7,3)-H(31,4).
    sep = {}
    for s, i, j in ((3, 1, 2), (15, 3, 4)):
        t, r = flip(s, i), flip(s, j)
        left, right = sharp(mark(t, i)), sharp(mark(r, j))
        key, = set(left) & set(right)
        assert left[key]*(-1)**i == -right[key]*(-1)**j
        sep[key] = -left[key]*(-1)**i
        for sign, w0, l in ((-1, t, i), (1, r, j)):
            d = sharp(mark(w0, l, True))
            k = min(d)
            sep[k] = sign*d[k]*(-1)**l
    def test(col):
        return sum(x*col.get(k, 0) for k, x in sep.items())
    assert len(sep) == 6 and all(not test(A[j]) for j in narrow)
    assert test(target) == 1 and test(A["L31"]) == 1
    runs["omitted_top"]["short_dual"] = [[k, a] for k, a in sep.items()]
    x = {k: Fraction(c) for k, c in runs["held_out"]["primal"].items()}
    assert x == {**{f"C{t}.{i}": (-1)**i for t, i in cones},
                 **{f"L{t}": 1 for t in ODD if t not in singles}}
    u = image(without.__getitem__, x)
    corrected = lin([(1, f), (1, u)])
    assert not image(B, u) and not image(sharp, corrected)
    w = {s: 1 for s in EVEN if s}
    assert corrected == image(W, w) and image(B, corrected) == b
    # Second solution after restoration is the single known filling.
    x0 = {**{f"C{t}.{i}": (-1)**i for t, i in cones},
          **{f"L{t}": -1 for t in singles}}
    assert image(A.__getitem__, x0) == target
    assert lin([(1, f), (1, image(restored.__getitem__, x0))]) == lin([(-1, W(0))])
    # Intentionally reverse one sign, then omit the exterior constraints.
    wrong = dict(x)
    wrong["L31"] = -wrong["L31"]
    residual = lin([(1, image(A.__getitem__, wrong)), (-1, target)])
    assert residual and not (residual.keys() & target.keys())
    restricted = [{k: v for k, v in A[j].items() if k in target} for j in narrow]
    assert engine["_solve"](restricted, target) is not None
    return dict(cone=[[t, i, (-1)**i] for t, i in cones], w=w, restore=x0,
                runs=runs, wrong_sign_outside=len(residual))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path, default=Path("../Riemann-Encabulator-2"))
    parser.add_argument("--save", type=Path)
    parser.add_argument("--replay", type=Path)
    args = parser.parse_args()
    engine = CC["SF"]["engine"](args.engine)
    raw = C["example"]()
    summary, _ = panel_check(raw, engine)
    print(summary)
    report = lift_check(raw, engine)
    for k, v in report["runs"].items():
        print(k, {a: b for a, b in v.items() if isinstance(b, int)},
              "dual" if "dual" in v else "primal", len(v.get("dual", v.get("primal"))))
    report.update(prime=C["P"], atlas=raw, coverage=summary,
                  scope="Five-pencil control. C<t>.<i> changes the first retained mark. L<t> is the full signed deletion. Masks are decimal, slots zero-based.")
    content = json.dumps(report, indent=2, sort_keys=True)+"\n"
    if args.replay:
        if args.replay.read_text(encoding="utf-8") != content:
            raise ValueError("certificate mismatch")
        print("replay ok")
    if args.save:
        with args.save.open("x", encoding="utf-8", newline="\n") as f:
            f.write(content)


if __name__ == "__main__":
    main()
