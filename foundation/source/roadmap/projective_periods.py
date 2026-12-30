"""Finite implementation of the projective period argument.

python -X utf8 -IB roadmap/projective_periods.py
python -X utf8 -IB roadmap/projective_periods.py --full --engine ../Riemann-Encabulator-2
Use exact rational coefficients over Z plus two copies of Z/2. Test the
actual list equations independently of the exterior-algebra construction.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import lcm
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")

SF = runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))
axpy, parity = SF["axpy"], SF["parity"]
O = (0, 0)


def add(x, y):
    return x[0]+y[0], x[1]^y[1]


def neg(x):
    return -x[0], x[1]


def sub(x, y):
    return x[0]-y[0], x[1]^y[1]


def total(xs):
    p = O
    for x in xs:
        p = add(p, x)
    return p


def weighted(pairs):
    a = {}
    for c, v in pairs:
        axpy(a, v, c)
    return a


def linear(x, f):
    return weighted((a, f(p, w)) for (p, w), a in x.items())


def mon(p, *w):
    if len(set(w)) < len(w):
        return {}
    return {(p, tuple(sorted(w))): Q(parity(w))}


def ext(x, y):
    return weighted((a*b, mon(add(p, q), *v, *w))
                    for (p, v), a in x.items() for (q, w), b in y.items())


def shift(x, t):
    return {(add(p, t), w): c for (p, w), c in x.items()}


def u(x):
    return weighted([(1, mon(O, x)), (1, mon(neg(x), neg(x)))])


def v(x):
    return weighted([(1, mon(O, x)), (-1, mon(neg(x), neg(x)))])


def contract(t, sign):
    # sign 0 gives ordinary deletion, 1 and -1 give d_U and d_V.
    out = {}
    for (p, w), a in t.items():
        for i, x in enumerate(w):
            z = w[:i]+w[i+1:]
            c = (-1)**i*a/(2 if sign else 1)
            axpy(out, {(p, z): c})
            if sign:
                axpy(out, {(sub(p, x), z): sign*c})
    return out


def dU(t):
    return contract(t, 1)


def dV(t):
    return contract(t, -1)


def project(t):
    out = {}
    for (p, w), a in t.items():
        q = sub(total(w), p)
        for r in (p, q):
            axpy(out, mon(r, *w), a/4)
            axpy(out, mon(neg(r), *map(neg, w)), -a/4)
    return out


def good(t):
    return all(O not in w and all(p != total(z) for i in range(len(w)+1)
                                   for z in combinations(w, i)) for p, w in t)


def allowed(p, w):
    return (len(set(w)) == len(w) and O not in w and p not in w
            and all(p != add(x, y) for x, y in combinations(w, 2)))


def fresh(*chains):
    return (1 + max((abs(p[0])+sum(abs(x[0]) for x in w)
                     for t in chains for p, w in t), default=0), 0)


def move(p, w, depth=0):
    assert allowed(p, w) and depth <= 3
    x = mon(p, *w)
    if good(x):
        return x, {}
    if p == O and total(w) != O:
        return move(total(w), w, depth+1)
    f = mon(p, fresh(x), *w)
    assert all(allowed(*key) for key in f)
    a = {}
    for (q, z), c in weighted([(1, x), (-1, contract(f, 0))]).items():
        y, b = move(q, z, depth+1)
        axpy(a, y, c)
        axpy(f, b, c)
    return a, f


def squares(flow):
    # flow is in the positive-edge orientation t_p v_x. The self-inverse
    # steps are included, and the algorithm never solves over a completion.
    if not flow:
        return {}
    scale = 2*lcm(*(t.denominator for t in flow.values()))
    edges = defaultdict(Counter)
    n = 0
    for (p, x), a in flow.items():
        if a < 0:
            p, x, a = sub(p, x), neg(x), -a
        edges[p][x] += int(scale*a)
        n += int(scale*a)
    path = []
    while n:
        p = base = next(y for y, m in edges.items() if m)
        if p != O:
            path.append(neg(p))
        while True:
            x = next(iter(edges[p]))
            edges[p][x] -= 1
            if not edges[p][x]:
                del edges[p][x]
            n -= 1
            path.append(x)
            p = sub(p, x)
            if p == base:
                break
        if p != O:
            path.append(p)
    ans = {}
    while path:
        j = path.index(neg(path[0]), 1)
        p = neg(total(path[:j]))
        for i in range(j-1, 0, -1):
            x, y = path[i:i+2]
            p = add(p, x)
            axpy(ans, shift(ext(v(x), v(y)), p), Q(-1, scale))
            path[i], path[i+1] = y, x
        assert path[1] == neg(path[0])
        del path[:2]
    assert dV(ans) == weighted((c, shift(v(x), p)) for (p, x), c in flow.items())
    return ans

def solve(t):
    z0, initial = {}, {}
    for (p, w), c in t.items():
        a, b = move(p, w)
        axpy(z0, a, c)
        axpy(initial, b, c)
    z = project(z0)
    assert project(t) == weighted([(1, z), (1, project(contract(initial, 0)))])
    assert good(z)
    w = dU(z)
    assert not dV(w) and not dU(w)
    flows = defaultdict(dict)
    for (p, (x, y)), c in w.items():
        for i, j, s in ((x, y, 1), (y, x, -1)):
            # Expand the first factor of U tensor V inclusively, retaining
            # the factor 1/2 of the second, unnormalized v_j.
            for q, h in ((p, i), (sub(p, i), neg(i))):
                axpy(flows[h], {(q, j): c*s/4})
    r = weighted((Q(-1, 2), ext(u(i), squares(flow))) for i, flow in flows.items())
    assert dV(r) == w
    b = fresh(r, w)
    r = weighted([(1, shift(r, neg(b))), (1, ext(v(b), w))])
    assert good(r) and dV(r) == w
    a = fresh(z, r)
    pref = weighted([(Q(1, 2), u(a)), (Q(-1, 2), shift(u(a), neg(a))),
                     (Q(1, 2), u(add(a, a)))])
    assert dU(pref) == mon(O) and not dV(pref)
    ans = ext(pref, weighted([(1, z), (-1, r)]))
    assert good(ans) and project(contract(ans, 0)) == z
    axpy(ans, initial)
    return ans


# Independent list coordinates. No U, V or group-ring contractions here.
def signed(terms):
    out = {}
    for a, s in terms:
        out.setdefault(a, set()).add(s)
    k = min(out)
    return (k, next(iter(out[k]))) if len(out[k]) == 1 else (k, 0)


@lru_cache(maxsize=65536)
def triangle(p, w):
    assert allowed(p, w)
    forms = []
    for r in (p, sub(total(w), p)):
        forms.append(((r, tuple(sorted(w))), parity(w)))
        a = tuple(neg(x) for x in w)
        forms.append(((neg(r), tuple(sorted(a))), -parity(a)))
    return signed(forms)


def rows(p, w):
    assert allowed(p, w)
    out = {}
    for i, x in enumerate(w):
        y, z = w[(i+1) % 3], w[(i+2) % 3]
        key, s = signed([((0, (a, b)), c) for a, b, c in
                         ((y, z, 1), (z, y, -1), (neg(y), neg(z), -1), (neg(z), neg(y), 1))])
        if s:
            axpy(out, {key: s})
        for a, sign in ((sub(p, y), 1), (sub(p, z), -1)):
            assert a not in (O, x)
            b = sub(x, a)
            key, s = signed([((1, (x, a)), 1), ((1, (x, b)), -1),
                             ((1, (neg(x), neg(a))), -1), ((1, (neg(x), neg(b))), 1)])
            if s:
                axpy(out, {key: sign*s})
    return out


def column(p, w):
    assert len(w) == 4 and allowed(p, w)
    out = {}
    for i in range(4):
        k, s = triangle(p, w[:i]+w[i+1:])
        if s:
            axpy(out, {k: (-1)**i*s})
    return out


def replay(t, f):
    assert linear(f, column) == t
    assert not linear(t, rows)


def test(points, sums, re2=None, limit=None):
    labels = sorted({k for w in combinations(points, 3) for p in sums
                     if allowed(p, w) for k, s in [triangle(p, w)] if s})
    ds = {k: rows(*k) for k in labels}
    kernels = list(SF["cycles"](labels, ds))
    if limit is not None:
        kernels = kernels[:limit]
    assert kernels
    used = set()
    verified = []
    costs, exterior = Counter(), set()
    for t in kernels:
        assert not linear(t, rows)
        f = solve(t)
        replay(t, f)
        verified.append(linear(f, column))
        costs[len(f)] += 1
        used.update(f)
        for k in f:
            exterior.update(column(*k))
    bad = next(t for t in labels if ds[t])
    try:
        replay(kernels[0], weighted([(2, solve(kernels[0]))]))
    except AssertionError:
        pass
    else:
        raise AssertionError("incorrect primitive was accepted")
    stats = dict(triangles=len(labels), checked=len(kernels), largest=max(costs),
                 columns=len(used), outside=len(exterior.difference(ds)))
    if re2:
        # Each column is the entire reconstructed primitive after collecting
        # all incidences, including cancellations outside the input labels.
        cols = verified


        a = re2["coverage"](labels, cols, ds)
        assert not a["missing"] and a["covered"] == a["wanted"] == len(kernels)
        assert re2["_solve"](cols, {bad: 1}) is None
        stats.update(rank=a["rank_A"], exterior_rank=a["rank_out"])
    return stats


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--full", action="store_true")
    p.add_argument("--engine", type=Path, default=Path("../Riemann-Encabulator-2"))
    args = p.parse_args()
    cases = [
        ([(i, 0) for i in (-3, -2, -1, 1, 2, 3)], [(i, 0) for i in range(-4, 5)]),
        ([(0, 1), (0, 2), (0, 3), (1, 0), (-1, 0), (1, 1)],
         [(i, j) for i in (-1, 0, 1) for j in range(4)])
    ]
    for pts, sums in cases:
        eng = SF["engine"](args.engine) if args.full else None
        print(test(pts, sums, eng, None if args.full else 1), flush=True)
