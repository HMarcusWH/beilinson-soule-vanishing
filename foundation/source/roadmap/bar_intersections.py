"""Check the combinatorial lemmas used for the all-degree support bound.

Run python -X utf8 -IB roadmap/bar_intersections.py. With --full add larger
cyclic and dihedral groups. The proof in BAR-INTERSECTIONS.md is by counting,
independent of these finite examples. All multiplications are local tables.
"""
from argparse import ArgumentParser
from itertools import permutations, product, combinations
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")


def group(k, dihedral):
    size = k*(1+int(dihedral))
    def mul(i, j):
        r, s = divmod(i, k)
        t, u = divmod(j, k)
        return k*(r ^ t)+(s+(-1)**r*u) % k
    tab = [[mul(i, j) for j in range(size)] for i in range(size)]
    inv = [r.index(0) for r in tab]
    return tab, inv


def check(k, dihedral, n):
    mul, inv = group(k, dihedral)
    N = len(inv)
    stats = Counter()
    def ordinary(w):
        s = set(w)
        return len(s) == n+1 and any(mul[i][j] not in s for i in s for j in s)
    def internal(w):
        return {w[:i]+w[i+1:]: i for i in range(1, n)}
    def ends(w):
        return (w[:-1], tuple(mul[inv[w[1]]][x] for x in w[1:]))
    def swap(w, i):
        return w[:i]+(w[i+1], w[i])+w[i+2:]
    def adjacent(w):
        return {swap(w, i) for i in range(1, n-1)}
    # All double owners of any pair of internal rows are determined by
    # their normalized prefix and suffix or by two common internal faces.
    for tail in permutations(range(1, N), n):
        w = (0,)+tail
        if not ordinary(w):
            continue
        stats["ordinary"] += 1
        rows = internal(w)
        assert not set(rows).intersection(ends(w))
        for u in adjacent(w):
            assert ordinary(u) and len(set(rows).intersection(internal(u))) == 2
        rep = []
        for f, h in permutations(rows, 2):
            a = f[1]
            v = f+(mul[a][h[-1]],)
            if ends(v) != (f, h):
                continue
            assert v[-1] != v[-2]
            if len(set(v)) == n+1:
                stats["full doubles"] += 1
                assert ordinary(v)
                assert not set(internal(v)).intersection(ends(w))
            else:
                rep.append(v)
                assert v[0] == v[-1]
                for i in range(1, n-1):
                    u = swap(w, i)
                    touched = {rows[f], rows[h]}.intersection((i, i+1))
                    if not touched:
                        assert not set(ends(v)).intersection(internal(u))
            # Order ambiguity in reconstructing a common superword.
            for u in adjacent(w):
                if set(ends(v)) <= set(internal(u)):
                    assert set(rows).intersection(internal(u)) == {f, h}
        assert len(rep) <= 1
        stats["repeated doubles"] += len(rep)
        for i, j in combinations(range(1, n-1), 2):
            if j == i+1:
                u = swap(swap(swap(w, i), j), i)
                assert not set(rows).intersection(internal(u))
                assert not adjacent(w).intersection(adjacent(u))
            else:
                u = swap(swap(w, i), j)
                assert not set(rows).intersection(internal(u))
                assert len(adjacent(w).intersection(adjacent(u))) == 2
    return stats


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true")
    args = p.parse_args()
    cases = [(6, False, 4), (3, True, 4), (7, False, 5)]
    if args.full:
        cases += [(k, b, n) for k, b in ((8, False), (4, True)) for n in (4, 5, 6)]
    for case in cases:
        print(case, dict(check(*case)), flush=True)
