"""Exact second-layer incidence tests, including optional independent RE2 replay.

The two flags --native and --checker reproduce and replay the committed
certificates. Without flags the suite is self-contained and uses Fraction.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
RECEIPTS = HERE / "ranks.json"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def subsets(t):
    return [t[:i] + t[i+1:] for i in range(len(t))]


def incidence(facets):
    order = sorted(facets)
    require(len(order) == len(set(order)), "duplicate facet")
    rows = sorted({s for t in order for s in subsets(t)})
    idx = {s: i for i, s in enumerate(rows)}
    entries = sorted([idx[s], j, str((-1)**i)]
                     for j, t in enumerate(order) for i, s in enumerate(subsets(t)))
    return {"format": "encabulator/sparse-matrix-v1", "rows": len(rows),
            "columns": len(order), "entries": entries}


def rank(matrix):
    """Sparse rational elimination. The native checker uses a different rank witness."""
    cols = [{} for _ in range(matrix["columns"])]
    for i, j, v in matrix["entries"]:
        cols[j][i] = Fraction(v)
    pivots = {}
    for c in cols:
        while c:
            r = min(c)
            if r not in pivots:
                pivots[r] = {i: v / c[r] for i, v in c.items()}
                break
            a = c[r]
            for i, v in pivots[r].items():
                t = c.get(i, 0) - a*v
                if t:
                    c[i] = t
                else:
                    c.pop(i, None)
    return len(pivots)


def closed(facets):
    degree = Counter(s for t in facets for s in subsets(t))
    return bool(degree) and min(degree.values()) >= 2


def parts(n):
    """Enumerate set partitions once by restricted growth strings."""
    def extend(t):
        if len(t) == n:
            yield t
        else:
            for a in range(max(t)+2):
                yield from extend(t+(a,))
    yield from extend((0,))


def exhaustive():
    """All four-element panels on six vertices, including subfamilies."""
    n = 6
    edges = list(combinations(range(n), 2))
    facets = [tuple(k for k in range(n) if k not in ij) for ij in edges]
    masks = {}
    for colors in parts(n):
        mask = sum(1 << k for k, (i, j) in enumerate(edges) if colors[i] != colors[j])
        require(mask not in masks, "partition collision")
        masks[mask] = max(colors)
    require(len(masks) == 203, "partition count")
    hist = Counter()
    for mask in range(1, 1 << len(edges)):
        family = [t for k, t in enumerate(facets) if (mask >> k) & 1]
        ok = closed(family)
        require(ok == (mask in masks), ("closure", mask))
        if ok:
            nullity = len(family) - rank(incidence(family))
            require(nullity == masks[mask], ("rank", family))
            hist[len(family)] += 1
    require(hist[5] == 6 and hist[8] == 15 and sum(hist.values()) == 202, hist)
    require(sorted(hist)[:2] == [5, 8], hist)
    print("All 32,767 nonempty families on six vertices. Closed by size", dict(sorted(hist.items())))


def examples():
    for d in range(3, 11):
        simplex = subsets(tuple(range(d+1)))
        bipyramid = [s + (i,) for s in subsets(tuple(range(d))) for i in (d, d+1)]
        for label, top in (("simplex", simplex), ("bipyramid", bipyramid)):
            require(closed(top) and not closed(top[1:]), label)
            for removed in (0, 1):
                yield f"{label}_{d}_delete_{removed}", incidence(top[removed:]), len(top)-1
    rp = [tuple(map(int, t)) for t in "123 124 135 146 156 236 245 256 345 346".split()]
    for d in (3, 4):
        require(closed(rp), "all ridges must be paired")
        yield f"projective_plane_suspended_{d-3}", incidence(rp), len(rp)
        rp = [t+(i,) for t in rp for i in (7, 8)]


def compact(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True)


def execute(cmd, success=True):
    p = subprocess.run(cmd, capture_output=True, text=True, timeout=60, check=False)
    require(p.returncode == (0 if success else 1), (cmd, p.stdout, p.stderr))
    info = json.loads(p.stdout)
    if success:
        require(info["checked"] is True, (cmd, info))
    else:
        require(info["kind"] == "certificate_rejected" and "rank" in info["error"], info)
    return info


def replay(native, checker, update):
    require(not update or (native and checker), "regeneration requires both binaries")
    expected = {} if update else json.loads(RECEIPTS.read_text(encoding="utf-8"))
    results = {}
    with tempfile.TemporaryDirectory() as work:
        mat, cert = (Path(work) / x for x in ("matrix.json", "cert.json"))
        for label, matrix, target in examples():
            require(rank(matrix) == target, label)
            mat.write_text(compact(matrix), encoding="utf-8")
            if native:
                res = execute([native, "rank", mat, "--out", cert])
                require(res["rank"] == target, label)
                receipt = json.loads(cert.read_text(encoding="utf-8"))
            else:
                receipt = expected[label]
                cert.write_text(compact(receipt), encoding="utf-8")
            require(receipt["kind"] == "rank" and receipt["certificate"]["rank"] == target, label)
            if checker:
                command = [sys.executable, "-IB", checker, cert, mat]
                ok = execute(command)
                require(ok["replay"]["rank"] == target, label)
                bad = json.loads(compact(receipt))
                bad["certificate"]["rank"] -= 1
                cert.write_text(compact(bad), encoding="utf-8")
                execute(command, False)
            results[label] = receipt
    if update:
        RECEIPTS.write_text(compact(results)+"\n", encoding="utf-8", newline="\n")
    else:
        require(results == expected, "rank receipts differ")
    print(len(results), "rational ranks verified locally")
    if native:
        print(len(results), "RE2 native rank certificates regenerated")
    if checker:
        print(len(results), "independent replays and", len(results), "tampered ranks rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, help="path to encabulator-linear")
    parser.add_argument("--checker", type=Path, help="path to RE2 verification/check_linear.py")
    parser.add_argument("--update", action="store_true", help="replace the saved rank certificates")
    args = parser.parse_args()
    exhaustive()
    replay(args.native, args.checker, args.update)


if __name__ == "__main__":
    main()
