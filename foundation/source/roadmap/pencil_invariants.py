"""Distinguish pencil orbits by their reduced ramification divisors.

From the repository root, run python -X utf8 -IB roadmap/pencil_invariants.py.
Requires python-flint 0.9.0. Use --all to include the 540 switched pencils
from all marked triples of the six specified fibres in pencil_star.py.
"""
from argparse import ArgumentParser
from pathlib import Path
import runpy

from flint import nmod_poly

if not __debug__:
    raise RuntimeError("Enable assertions")

folder = Path(__file__).parent
C = runpy.run_path(str(folder / "mixed_curve.py"))
p, origin = C["P"], C["O"]
x = nmod_poly([0, 1], p)
f = x**3-x+1


def invariant(m, rows):
    """Trace of x(3r-m) over six simple critical points r."""
    assert C["pencil"](m, rows)
    # The original pencil y has a triple fibre at infinity. Its
    # ramification divisor is nonreduced, unlike the others below.
    if m == origin:
        assert all(len(set(y for _, y in row)) == 1 for row in rows)
        return None
    u, v = m
    assert v

    def quadratic(row):
        a, b = C["section"](m, row)
        assert a
        return (a*x+b)*(x-u)-v

    q, r = map(quadratic, rows[:2])
    # W = 2y * ((y-q)'(y-r)-(y-q)(y-r)') = A + yB.
    A = f.derivative()*(q-r)+2*f*(r.derivative()-q.derivative())
    B = 2*(q.derivative()*r-r.derivative()*q)
    R, rem = divmod(A**2-f*B**2, (x-u)**2)
    assert rem.is_zero() and R.degree() == 6 and R.gcd(R.derivative()).is_one()
    assert R(u) != 0

    def inv(t):
        g, b, _ = t.xgcd(R)
        assert g.is_one() and (t*b) % R == 1
        return b

    y = -A*inv(B) % R
    assert (y**2-f) % R == 0
    # Addition in the rank-six finite etale algebra.
    def step(a, b, d, e, slope):
        xx = (slope**2-a-d) % R
        yy = ((a-xx)*slope-b) % R
        assert (yy**2-xx**3+xx-1) % R == 0
        return xx, yy

    l = (3*x*x-1)*inv(2*y) % R
    a, b = step(x, y, x, y, l)
    l = (y-b)*inv(x-a) % R
    a, b = step(x, y, a, b, l)
    l = (b+v)*inv(a-u) % R
    a, b = step(a, b, u, -v, l)
    return sum(int((a*x**i % R)[i]) for i in range(6)) % p


def check(all_satellites):
    raw = C["example"]()
    scores = {}
    for t, (m, pairs) in raw.items():
        if not C["even"](t):
            scores[t] = invariant(m, C["complete"](pairs, m))
    print("control", {t: scores[t] for t in (1, 2, 4, 8, 16)})
    assert len(set(scores.values())) == 16 and scores[16] is None
    print("all odd masks", len(scores))
    if all_satellites:
        marks = {}
        from itertools import combinations, product
        roots = C["ROOTS"] + ((83719172, 448874677, 467415334),
                              (249639928, 258452289, 491916966))
        rows = [tuple((a, c) for a in rs) for rs, c in
                zip(roots, C["VALUES"]+(7, 14), strict=True)]
        assert C["pencil"](origin, rows)
        for J in combinations(range(6), 3):
            for slots in product(range(3), repeat=3):
                A = tuple(zip(J, slots, strict=True))
                m = C["neg"](C["total"](rows[i][j] for i, j in A))
                pairs = tuple(rows[i][:j]+rows[i][j+1:] for i, j in A)
                marks[A] = invariant(m, C["complete"](pairs, m))
        assert len(set(marks.values())) == 540 and None not in marks.values()
        print("switched pencils", len(marks))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true")
    check(parser.parse_args().all)
