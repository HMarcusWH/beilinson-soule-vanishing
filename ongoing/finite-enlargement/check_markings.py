"""Check the marked-coordinate hypotheses used by the companion Lean lemmas.

Uses the two supplied cubes.py files. No third-party packages are needed.
"""
from collections import Counter, defaultdict, deque
from importlib.util import module_from_spec, spec_from_file_location
from math import gcd
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]/"contributions"/"finite-enlargement"
sys.path.insert(0, str(HERE))
from verify_seven import verify_manifest


def rank(rows):
    # Fraction-free rational elimination, normalizing the content at every step.
    basis = {}
    for row in rows:
        a = list(row)
        for i in range(len(a)):
            if not a[i]:
                continue
            if i not in basis:
                basis[i] = a
                break
            b = basis[i]
            a = [b[i]*x-a[i]*y for x, y in zip(a, b, strict=True)]
            content = gcd(*a)
            if content > 1:
                a = [v//content for v in a]
    return len(basis)


def augmentation(data, keep):
    def row(word):
        a = [0]*len(data["slots"])
        for j in word:
            a[abs(j)-1] += 1 if j > 0 else -1
        return a
    before = [row(w) for w in data["R"]]
    all_added = [row(w) for w in data["A"]]
    r = rank(before)
    s = rank(before+all_added)
    assert rank(before+[all_added[j] for j in keep]) == s
    return r, s


def check(case, folder, expected):
    spec = spec_from_file_location("directions_"+case, folder/"cubes.py")
    m = module_from_spec(spec)
    spec.loader.exec_module(m)
    colors = (1, 2, 3, 4)
    directions = m.L[5]
    marked = set(m.allmarked(colors))
    cells = m.cells(colors)
    assert len(marked) == 16*len(cells)
    assert all(m.canonical(a) == (a, 1) for a in cells)
    assert set(directions) == {m.neg(t) for t in directions}
    # Each new transport is a permutation on all marked tuples.
    for d in directions:
        inv = m.neg(d)
        for i in colors:
            for a in m.L[i]:
                b = m.across(d, a)
                assert b in m.L[i] and m.across(inv, b) == a
    # Build rows on canonical coordinates by applying L to basis columns.
    rows = defaultdict(Counter)
    for x in cells:
        for y, n in m.lap({x: 1}, directions).items():
            rows[y][x] += n
    # Verify the marked formula on every coefficient of every basis vector.
    # This includes the negative markings as well as canonical corners.
    for c in marked:
        rep, sign = m.canonical(c)
        assert sign in (-1, 1)
        for i in range(4):
            assert m.canonical(m.flip(c, i)) == (rep, -sign)
        rhs = Counter({rep: sign*len(directions)})
        for d in directions:
            b, t = m.canonical(m.shift(c, d))
            rhs[b] -= t
        assert m.sparse(rhs) == {x: sign*n for x, n in rows[rep].items()}
    # A component only needs to contain an orientation reversal of each
    # marking. Here there is even a single component.
    start = min(marked)
    seen, todo = {start: 0}, deque([start])
    while todo:
        c = todo.popleft()
        for d in directions:
            b = m.shift(c, d)
            if b not in seen:
                seen[b] = seen[c]+1
                todo.append(b)
    assert set(seen) == marked
    assert all(m.flip(c, 0) in seen for c in marked)
    data = json.loads((folder/"square.json").read_bytes())
    proof = json.loads((HERE/(case+".json")).read_bytes())
    r, s = augmentation(data, proof["keep"])
    assert (len(seen), max(seen.values()), r, s) == expected
    print(case, len(cells), "old cells,", len(seen), "marked rows,",
          len(seen)*4, "sign checks, depth", max(seen.values()))
    print("rational augmentation ranks", r, s, "difference", s-r)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    verify_manifest()
    check("functions", BASE, (4096, 6, 14, 17))
    check("gaussian", BASE/"rational", (7680, 4, 21, 23))
    print("PASS marked energy hypotheses and rational augmentation ranks")
