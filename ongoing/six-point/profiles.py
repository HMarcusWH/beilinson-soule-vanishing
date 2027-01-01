"""Compute exact worst-case support for all input lengths over small finite fields."""
from itertools import combinations
from math import gcd, lcm
from verify import Field, Frames, require


def primitive(v):
    g = gcd(*v)
    if not g:
        return v
    if next(x for x in v if x) < 0:
        g = -g
    return tuple(x//g for x in v)


def eliminate(v, row, i):
    return primitive(tuple(row[i]*a-v[i]*b for a, b in zip(v, row))) if v[i] else v


def reduce_rows(rows):
    """Integer representatives of an echelon basis over Q."""
    basis = {}
    for v in rows:
        for i, row in basis.items():
            v = eliminate(v, row, i)
        if any(v):
            i = next(i for i, x in enumerate(v) if x)
            basis[i] = primitive(v)
    return basis


def nullspace(rows, n):
    b = reduce_rows(rows)
    for i in reversed(list(b)):
        for j in b:
            if j != i:
                b[j] = eliminate(b[j], b[i], i)
    for j in range(n):
        if j not in b:
            v = [0]*n
            v[j] = 1
            for i, row in b.items():
                a = -v[j]*row[j]
                g = gcd(a, row[i])
                v = [x*(row[i]//g) for x in v]
                v[i] = a//g
            yield j, tuple(v)


def annihilators(vectors, k, n):
    out = set()
    for part in combinations(vectors, k):
        forms = tuple(v for _, v in nullspace(part, n))
        if len(forms) == n-k:
            out.add(forms)
    return sorted(out)


def contains(forms, vec):
    return all(sum(a*b for a, b in zip(f, vec)) == 0 for f in forms)


def dictionary(f):
    frame = Frames(f)
    pentads = sorted({r for a, b in combinations(range(2, f.q), 2)
                      for r, s in [frame.orbit((-1, 0, 1, a, b))] if s})
    boundaries = [frame.collect(frame.delete((-1, 0, 1, *r))) for r in pentads]
    lower = [tuple(d.get(k, 0) for d in boundaries) for k in sorted(set().union(*boundaries))]
    six = {primitive(tuple(d.get(k, 0) for k in pentads)) for d in frame.all_columns(6)}
    six = sorted(v for v in six if any(v))
    require(all(contains(lower, v) for v in six), "deletion squared")
    require(len(reduce_rows(six)) + len(reduce_rows(lower)) == len(pentads), "dimension")
    return pentads, lower, six


def cover_test(lower, six, n, dim):
    # For every t < dim, any cycle carried by t rows must lie in a span
    # of at most t base columns. Check the entire subspace at once.
    for t in range(1, dim):
        spaces = None
        for idx in combinations(range(n), t):
            small = [v for _, v in nullspace([tuple(v[i] for i in idx) for v in lower], t)]
            if not small:
                continue
            if spaces is None:
                spaces = annihilators(six, t, n)
            vectors = [tuple(dict(zip(idx, v)).get(i, 0) for i in range(n)) for v in small]
            require(any(all(contains(forms, v) for v in vectors) for forms in spaces),
                    f"cover failed on {idx}")


def cycles(lower, n, cap, avoid=()):
    # Enumerate free integral coordinates and uniquely solve for pivot coordinates.
    # An integral pivot may be smaller than the corresponding primitive basis entry.
    basis = sorted(nullspace(lower, n), key=lambda pair: -sum(map(abs, pair[1])))
    free = [j for j, _ in basis]
    pivots = [i for i in range(n) if i not in free]
    denominator = lcm(*(v[j] for j, v in basis))
    weights = [tuple(v[i]*(denominator//v[j]) for i in pivots) for j, v in basis]

    # Remaining entries can move pivot i by at most max_i times
    # their total absolute mass. Test the most displaced coordinate
    # and the full 1-norm. All bounds below use scaled integers.
    maxima = []
    for pos in range(len(basis)):
        tail = weights[pos+1:]
        maxima.append(([max([denominator]+[abs(w[i]) for w in tail])
                        for i in range(len(pivots))],
                        max([denominator]+[sum(map(abs, w)) for w in tail])))

    # For the last threshold discard points on a hyperplane as soon as
    # every variable occurring in its equation has been assigned.
    tests = [[] for _ in basis]
    for (form,) in avoid:
        coeffs = [form[sorted(free).index(i)] for i in free]
        last = max(i for i, a in enumerate(coeffs) if a)
        tests[last].append((coeffs[last], tuple((j, a) for j, a in enumerate(coeffs[:last]) if a)))

    def step(rem, z, values):
        if len(z) == len(basis):
            if (not any(z) or sum(map(abs, values)) > rem*denominator
                    or any(v % denominator for v in values)):
                return
            vector = [0]*n
            for i, x in zip(free, z):
                vector[i] = x
            for i, v in zip(pivots, values):
                vector[i] = v//denominator
            if gcd(*vector) == 1:
                yield sum(map(abs, vector)), tuple(vector[i] for i in sorted(free)), tuple(vector)
            return
        w = weights[len(z)]
        limits, total = maxima[len(z)]
        lo, hi = (-rem if any(z) else 0), rem
        # |x+a*y| <= (rem-|a|)*lim for every pivot, hence also the
        # two linear inequalities with coefficients ±y + lim.
        for x, y, lim in zip(values, w, limits):
            if y+lim > 0:
                hi = min(hi, (rem*lim-x)//(lim+y))
                lo = max(lo, -((rem*lim+x)//(lim+y)))
            if lim-y > 0:
                hi = min(hi, (rem*lim+x)//(lim-y))
                lo = max(lo, -((rem*lim-x)//(lim-y)))
            if hi < lo:
                return
        blocked = set()
        for c, seen in tests[len(z)]:
            v = -sum(z[j]*b for j, b in seen)
            if v % c == 0:
                blocked.add(v//c)
        for a in range(lo, hi+1):
            if a in blocked:
                continue
            nxt = tuple(x+a*y for x, y in zip(values, w))
            if sum(map(abs, nxt)) <= (rem-abs(a))*total:
                yield from step(rem-abs(a), z+[a], nxt)

    yield from step(cap, [], (0,)*len(pivots))


def profile(f, cap, last):
    pentads, lower, six = dictionary(f)
    n = len(pentads)
    free = [i for i, _ in nullspace(lower, n)]
    dim = len(free)
    cover_test(lower, six, n, dim)
    compressed = [tuple(v[i] for i in free) for v in six]
    changes = []
    if not dim:
        return pentads, changes
    # Find the first dim−1 thresholds in one pass. Each independent
    # subset extends to an independent subset of every larger size up to dim.
    spaces = []
    if dim > 1:
        for length, v, vector in sorted(cycles(lower, n, cap)):
            while not any(contains(forms, v) for forms in spaces):
                changes.append((length, vector))
                if len(changes) == dim-1:
                    break
                spaces = annihilators(compressed, len(changes), dim)
            if len(changes) == dim-1:
                break
        require(len(changes) == dim-1, "increase enumeration cap")
    # The final step excludes hyperplanes only.
    planes = annihilators(compressed, dim-1, dim)
    winner = min(cycles(lower, n, last, planes), default=None)
    require(winner is not None, "increase last enumeration cap")
    changes.append((winner[0], winner[2]))
    return pentads, changes


def fields():
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        yield Field(p)
    for p, mod in [(2,[1,1,1]),(2,[1,1,0,1]),(3,[1,0,1]),(2,[1,1,0,0,1]),
                   (5,[2,0,1]),(3,[1,2,0,1]),(2,[1,0,1,0,0,1])]:
        yield Field(p, mod)


EXPECTED = {
    2: [], 3: [], 4: [], 5: [], 7: [], 8: [], 9: [], 11: [6], 13: [], 16: [6],
    17: [5], 19: [4, 8], 23: [6, 8, 12], 25: [3, 3, 11], 27: [4, 6, 10, 24],
    29: [5, 7, 7, 12, 25], 31: [4, 6, 8, 12, 20, 46], 32: [6, 8, 8, 14, 22, 40],
}


if __name__ == "__main__":
    require(sorted(EXPECTED) == sorted(f.q for f in fields()), "missing field")
    for f in sorted(fields(), key=lambda f: f.q):
        bounds = [0, 0] + EXPECTED[f.q]
        rows, changes = profile(f, *bounds[-2:])
        actual = [length for length, _ in changes]
        require(actual == EXPECTED[f.q], "incorrect profile")
        print(f.q, len(rows), actual, flush=True)
