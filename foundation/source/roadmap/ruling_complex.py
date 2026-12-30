"""Finite incidence audit for the simultaneous lifting test in DEL-PEZZO.md.

Run python -X utf8 -IB roadmap/ruling_complex.py --engine ../RE2-alpha11
Add --large to audit the next row by bit elimination. No curve sampling.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")


def add(*a):
    return tuple(map(sum, zip(*a, strict=True)))


def times(x, c=-1):
    return tuple(c*y for y in x)


def cup(x, y):
    return x[0]*y[0]-sum(a*b for a, b in zip(x[1:], y[1:], strict=True))


def orbit(n):
    # A class d H - sum b_i E_i is stored as d, b_1,...,b_{n+1}.
    H = (1,)+(0,)*(n+1)
    E = [(0,)+tuple(-(i == j) for j in range(n+1)) for i in range(n+1)]
    f = [add(H, times(x)) for x in E]
    frame = (f[0], f[1], add(f[0], times(E[1])), *E[2:])
    # All simple reflections in the plane chart.
    roots = [add(x, times(y)) for x, y in zip(E, E[1:])]
    roots.append(add(H, *(times(x) for x in E[:3])))
    anti = (3,)+(1,)*(n+1)
    assert all(cup(x, x) == -2 and cup(x, anti) == 0 for x in roots)

    def reflection(a, x):
        return add(x, times(a, cup(a, x)))

    def images(x):
        data = {x}
        todo = [x]
        while todo:
            u = todo.pop()
            for a in roots:
                y = reflection(a, u)
                if y not in data:
                    data.add(y)
                    todo.append(y)
        return sorted(data)

    lines, rulings = images(E[0]), images(f[0])
    assert len(lines)==[0, 0, 6, 10, 16, 27, 56, 240][n]
    assert len(rulings)==[0, 0, 3, 5, 10, 27, 126, 2160][n]
    assert all(cup(x, x) == -1 and cup(anti, x) == 1 for x in lines)
    assert all(cup(x, x) == 0 and cup(anti, x) == 2 for x in rulings)

    def label(x):
        return rulings.index(x)

    graph = [set(j for j, v in enumerate(rulings) if cup(u, v) == 1) for u in rulings]
    deg = 1 << (n-1)
    assert set(map(len, graph)) == {deg}
    u, v, *b = frame
    assert b == [x for x in b if x in lines and cup(u, x) == cup(v, x) == 0]
    assert set(b) == {x for x in lines if cup(u, x) == cup(v, x) == 0}
    assert set(y for y in lines if not cup(u, y)) == set(b) | {add(u, times(y)) for y in b}
    paired = {ij: label(add(u, v, *(times(b[i]) for i in ij)))
              for ij in combinations(range(n), 2)}
    assert set(paired.values()) == graph[label(u)] & graph[label(v)]
    for ij, kl in combinations(paired, 2):
        assert (paired[ij] in graph[paired[kl]]) == bool(set(ij) & set(kl))
    even = {tuple(I): label(add(v, times(u, j//2), *(times(b[i]) for i in I)))
            for j in range(0, n+1, 2) for I in combinations(range(n), j)}
    assert set(even.values()) == graph[label(u)]
    for I, J in combinations(even, 2):
        assert (even[I] in graph[even[J]]) == (len(set(I)^set(J)) == 2)
    # Identify the two graphs with the concrete Lean instances. Add a loop at
    # every vertex when testing a cochain, with value zero on repeated slots.
    if n == 4:
        nodes = []
        for i in range(len(rulings)):
            if i not in nodes:
                j, = set(range(10))-graph[i]-{i}
                nodes.extend([i, j])
        assert all((nodes[j] in graph[nodes[i]]) == (i != j and (i ^ j) != 1)
                   for i in range(10) for j in range(10))
    if n == 5:
        centre = label(u)
        spin = {sum(1 << i for i in I if i < 4): v for I, v in even.items()}
        assert len(spin) == 16
        far = sorted(set(range(27))-{centre}-graph[centre])
        outer = {}
        for vertex in far:
            key = sum(1 << i for i, a in spin.items() if vertex in graph[a])
            assert key not in outer
            outer[key] = vertex
        assert all((spin[i] in graph[spin[j]]) ==
                   (i != j and (i ^ j).bit_count() <= 2)
                   for i in spin for j in spin)
        masks = [sum(1 << x for x in range(16)
                     if ((x | ((x.bit_count() & 1) << 4)) >> (i//2)) & 1 == i % 2)
                 for i in range(10)]
        assert set(masks) == set(outer)
        nodes = [outer[m] for m in masks]
        assert all((nodes[j] in graph[nodes[i]]) == (i != j and (i ^ j) != 1)
                   for i in range(10) for j in range(10))
        code = sum(m << (16*i) for i, m in enumerate(masks))
        assert code == 0x69969669ff0000fff0f00f0fcccc3333aaaa5555
        print("Lean spin mask", hex(code), "27 vertices checked")
    for x in lines:
        assert sum(not cup(y, x) for y in rulings) == [0, 0, 2, 3, 5, 10, 27, 126][n]

    # The frames are connected by explicit isometries. These move any ordered
    # edge to any other and permute the n contracted lines in its stabilizer.
    gens = [[label(reflection(a, v)) for v in rulings] for a in roots]
    start = (label(u), label(v))
    full = {start}
    todo = [start]
    while todo:
        i, j = todo.pop()
        for g in gens:
            e = (g[i], g[j])
            if e not in full:
                full.add(e)
                todo.append(e)
    assert len(full) == deg*len(rulings)
    for x, y in combinations(b, 2):
        assert add(x, times(y)) in images(roots[0]) or n == 2
    return graph


def cliques(graph, r):
    faces = [[(i,) for i in range(len(graph))]]
    while len(faces) < r:
        out = []
        for f in faces[-1]:
            a = set.intersection(*(graph[i] for i in f))
            out.extend(f+(j,) for j in sorted(a) if j > f[-1])
        faces.append(out)
    return faces


def boundary(small, big):
    ix = {s: i for i, s in enumerate(small)}
    return [{ix[t[:i]+t[i+1:]]: (-1)**i for i in range(len(t))} for t in big]


def check_square(x, y):
    for col in y:
        val = Counter()
        for i, a in col.items():
            for j, c in x[i].items():
                val[j] += a*c
        assert not any(val.values())


def binary_rank(cols):
    piv = {}
    for c in cols:
        x = sum(1 << i for i in c)
        while x:
            k = x.bit_length()-1
            if k not in piv:
                piv[k] = x
                break
            x ^= piv[k]
    return len(piv)


def run(eng, large):
    for n in range(2, 7 if large else 6):
        graph = orbit(n)
        F = cliques(graph, 5 if n == 6 else min(n+1, 4))
        B = [boundary(x, y) for x, y in zip(F, F[1:])]
        for x, y in zip(B, B[1:]):
            check_square(x, y)
        if n == 4:
            wrong = [c.copy() for c in B[1]]
            i = min(wrong[0])
            wrong[0][i] *= -1
            try:
                check_square(B[0], wrong)
            except AssertionError:
                print("wrong incidence sign rejected")
            else:
                raise AssertionError("altered sign accepted")
        R = [binary_rank(x) for x in B]
        if n <= 5:
            exact = [eng["rank"](x) for x in B]
            assert exact == R
        assert R[0]+1 == len(F[0])
        assert all(R[j]+R[j+1] == len(F[j+1]) for j in range(len(R)-1))
        print("n", n, "cliques", list(map(len, F)), "ranks", R,
              "RE2 and mod 2" if n <= 5 else "mod 2", flush=True)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path, default=Path("../RE2-alpha11"))
    p.add_argument("--large", action="store_true")
    args = p.parse_args()
    engine = runpy.run_path(str(Path(__file__).with_name("split_fillings.py")))["engine"]
    run(engine(args.engine), args.large)
