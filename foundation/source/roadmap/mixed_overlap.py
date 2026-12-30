"""Run python -X utf8 -IB roadmap/mixed_overlap.py --engine ../Riemann-Encabulator-2.

Two five-dimensional cubes sharing the first pentad. Include all triples
on the six specified fibres of each common pencil, even those occurring
in neither cube. Also check the map on the relative rows alone.
"""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")

L = runpy.run_path(str(Path(__file__).with_name("mixed_lifts.py")))
C = L["C"]
signed, I, ODD, EVEN = (L[k] for k in ("signed", "I", "ODD", "EVEN"))


def check(engine):
    signs = L["universal"]()
    locations, orbits, deletes = {}, {}, {}
    labels, coefficients = {}, []
    new_only, crossed, old = set(), set(), set()
    X, M = C["initial"]((0, 0, 0, 0))
    panels = {}
    pentads = []
    for index, t in enumerate(((131, 470250014), (182, 805253543))):
        assert C["on_curve"](t)
        d = C["atlas"](X, M, C["config"](X, M, t), t)
        pentads.append(d)
        for mask in ODD:
            m, Z = d[mask]
            r = C["complete"](Z, m)
            if mask.bit_count() == 1:
                i = mask.bit_length()-1
                P = panels.setdefault((0, mask), list(r[:i]+r[i+1:]))
                assert P[:4] == list(r[:i]+r[i+1:])
                P.append(r[i])
            else:
                panels[index, mask] = list(r)
    for (q, mask), G in panels.items():
        C["pencil"](C["total"](G[0]), G)
        for a in combinations(range(len(G)), 3):
            r = tuple(G[i] for i in a)
            k, s = signed(r)
            assert k not in locations
            loc = len(locations)
            locations[k] = (loc, s)
            if len(G) == 6:
                if max(a) < 4:
                    old.add(loc)
                elif a[-2] == 4:
                    crossed.add(loc)
            else:
                assert len(G) == 5
            if len(G) == 5 or max(a) >= 4:
                new_only.add(loc)
            if k not in orbits:
                z = L["orbit"](r, signs)
                assert not (set(z) & orbits.keys())
                idx = len(orbits)//40
                orbits.update({l: (idx, c) for l, c in z.items()})
            name, c = orbits[k]
            labels[loc] = {("p", name): s*c}
            for h, row in L["delete"](r):
                x, sign = signed(row)
                deletes.setdefault(x, len(deletes))
                labels[loc]["d", deletes[x]] = h*sign
    assert len(locations) == 320 and len(crossed) == 20 and len(old) == 20
    assert len(deletes) == 295 and len(orbits) == 170*40
    assert all(sum(list(labels[x].keys())[0] == list(v.keys())[0]
                   for v in labels.values()) == 1 for x in crossed)
    for index, d in enumerate(pentads):
        for s in EVEN:
            if not s:
                continue
            def entry(i):
                t = C["flip"](s, i)
                return L["B"](L["marked"](d, t, i))
            col = L["lin"](((-1)**i, entry(i)) for i in I)
            v = {locations[k][0]: a*locations[k][1] for k, a in col.items()}
            assert len(v) == 20 and not (v.keys() & crossed)
            coefficients.append(v)
    all_rows = engine["coverage"](list(labels), coefficients, labels)
    assert all_rows["wanted"] == all_rows["covered"] == 29
    # Delete the old coordinates and every equation in which one occurs.
    protected = set().union(*(labels[x] for x in old))
    rel = {x: {k: v for k, v in labels[x].items() if k not in protected} for x in new_only}
    rc = [{x: v for x, v in c.items() if x in new_only} for c in coefficients]
    relative = engine["coverage"](sorted(new_only), rc, rel)
    assert relative["covered"] == relative["wanted"] == 28
    return all_rows, relative


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path, default=Path("../Riemann-Encabulator-2"))
    print(check(L["CC"]["SF"]["engine"](p.parse_args().engine)))
