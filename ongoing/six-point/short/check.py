"""Exact finite part of Short.md. Python 3.12, standard library only."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd


def require(ok, message):
    if not ok:
        raise ValueError(message)


# Sparse Z[X,Y], with graded lexicographic leading term.
def order(k):
    return sum(k), k


class Poly(dict):
    def __sub__(self, other):
        out = Poly(self)
        for k, v in other.items():
            out[k] = out.get(k, 0) - v
            if not out[k]:
                del out[k]
        return out

    def __add__(self, other):
        return self - (Poly() - other)

    def shift(self, i, j, c=1):
        return Poly({(a+i, b+j): c*v for (a, b), v in self.items() if c*v})

    def __mul__(self, other):
        out = Poly()
        for (i, j), c in other.items():
            out = out - self.shift(i, j, -c)
        return out

    def quotient(self, divisor):
        # Exact division by a polynomial with leading coefficient +/-1.
        (a, b) = max(divisor, key=order)
        c = divisor[a, b]
        require(abs(c) == 1, 'non-unit leading term')
        q = Poly()
        rem = self
        while rem:
            i, j = max(rem, key=order)
            if i < a or j < b:
                return None
            v = rem[i, j] * c
            q[i-a, j-b] = v
            rem = rem - divisor.shift(i-a, j-b, v)
        return q


zero, one = Poly(), Poly({(0, 0): 1})
x, y = one.shift(1, 0), one.shift(0, 1)
anchors = [(one, zero), (zero, one), (one, one)]
A = anchors + [(x, one), (y, one)]
B = anchors + [(x, one), (one, one-y)]


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def cross(a, b, c, d):
    return det(a, c)*det(b, d), det(a, d)*det(b, c)


def identifies(source, target, perm, sign, relation):
    require(sorted(perm) == list(range(5)), 'not a permutation')
    inversions = sum(i > j for t, i in enumerate(perm) for j in perm[t+1:])
    require((-1)**inversions == sign, 'incorrect orientation')
    a, b, c, d, e = (source[i] for i in perm)
    for u, v in zip((d, e), target[3:]):
        if det(cross(a, b, c, u), v).quotient(relation) is None:
            return False
    return True


# The first four factors force even identifications. The others cannot vanish
# in the branch x != y, x != r(y), y != r(y) on distinct pentads.
good = [x*y-x-x+one, x*y-x+y, x*x-x+one, x-y-one]
bad = [x, x-one, y, y-one, x-y, x*y-x+one, y*y-y+one]
witnesses = [(0, 2, 4, 3, 1), (1, 0, 3, 2, 4), (2, 0, 1, 3, 4), (2, 3, 0, 1, 4)]


def faces(L):
    return [cross(*(L[:i] + L[i+1:])) for i in range(3)]


def choices(u, v, same_sign):
    # Apply an odd twist to v iff the induced face signs are the same.
    a, b = v
    if same_sign:
        a = b-a
    for _ in range(3):
        q = det(u, (a, b))
        require(q, 'unexpected identity')
        for factor in bad:
            while (t := q.quotient(factor)) is not None:
                q = t
        yield q
        a, b = b, b-a


def systems():
    rows = faces(A) + faces(B)
    signs = [1, -1, 1, -1, 1, -1]
    # By cyclic symmetry 0 has a cross partner. Pair the four other slots.
    for j in (3, 4, 5):
        for k in range(2, 6):
            if k == j:
                continue
            last = tuple(i for i in range(2, 6) if i not in (j, k))
            pairs = [(0, j), (1, k), last]
            yield from product(*(choices(rows[u], rows[v], signs[u] == signs[v])
                                 for u, v in pairs))


# Every test is a product of the permitted factors. Finding ONE such product
# in the span suffices. Failure to find one proves nothing.
factors = good + bad + [bad[-1]*bad[-1], good[2]*good[2]]
tests = factors + [u*v for u, v in combinations_with_replacement(factors, 2)]
tests.append(good[2]*good[3]*bad[-1])


def prime_divisors(n):
    n = abs(n)
    d = 2
    while d*d <= n:
        if n % d == 0:
            yield d
        while n % d == 0:
            n //= d
        d += 1
    if n > 1:
        yield n


def eliminate(row, basis, p):
    # Fraction-free. Multipliers on row are always units in the current
    # characteristic, or a separately checked prime is recorded at insertion.
    if p:
        row = Poly({k: v % p for k, v in row.items() if v % p})
    while row:
        pivot = max(row, key=order)
        if pivot not in basis:
            break
        ref = basis[pivot]
        row = row.shift(0, 0, ref[pivot]) - ref.shift(0, 0, row[pivot])
        if p:
            row = Poly({k: v % p for k, v in row.items() if v % p})
    return row


def prove(equations, *, units_only=False, p=0):
    basis = {}
    exceptions = set()
    for degree in range(9):
        for f in equations:
            extra = degree - max(map(sum, f))
            for i in range(extra+1):
                row = eliminate(f.shift(i, extra-i), basis, p)
                if not row:
                    continue
                pivot = max(row, key=order)
                if not p and abs(row[pivot]) != 1:
                    if units_only:
                        continue
                    d = gcd(*row.values())
                    exceptions.update(prime_divisors(d))
                    row = Poly({k: v//d for k, v in row.items()})
                    exceptions.update(prime_divisors(row[pivot]))
                basis[pivot] = row
        if any(not eliminate(t, basis, p) for t in tests):
            return exceptions
    return None


def one_cross_pair():
    v = one-x
    word = anchors + [(x, one), (one, v)]
    a, b, c = faces(word)
    odd = v*v+one
    cyclo = v*v*v*v-v*v*v+v*v-v+one
    # Compare P_1 with r^i(P_2). Once the prohibited factors are removed,
    # these equations respectively have no roots, force odd, or force cyclo.
    for expected in [one, odd, cyclo]:
        f = det(b, c)
        require(f, "unexpected identity")
        for factor in [x, v, good[2]]:
            while (q := f.quotient(factor)) is not None:
                f = q
        require(f in [expected, zero-expected], 'wrong internal factor')
        c = c[1], c[1]-c[0]
    require(identifies(word, word, (0, 2, 3, 4, 1), -1, odd), 'odd stabilizer')
    inverse = anchors + [(v-one, v), (v, one)]
    cube = anchors + [(one-v*v*v, one), (one, v*v*v)]
    require(identifies(word, inverse, (0, 2, 1, 4, 3), 1, cyclo), 'inverse')
    require(identifies(word, cube, (0, 4, 3, 1, 2), -1, cyclo), 'cube')
    n, d = a
    require((n*n-n*d-n*d-n*d+d*d).quotient(cyclo) is not None, 'residual row')


def main():
    one_cross_pair()
    for perm, relation in zip(witnesses, good, strict=True):
        require(identifies(A, B, perm, 1, relation), 'bad projective identity')
    require(not identifies(A, B, witnesses[0], 1, good[1]), 'wrong relation accepted')
    require(prove([x-y-one-y*y], units_only=True) is None, 'negative control accepted')
    cases = Counter()
    primes = Counter()
    for eqs in systems():
        if prove(eqs, units_only=True) is not None:
            cases['integral'] += 1
            continue
        exceptional = prove(eqs)
        require(exceptional is not None, f'inconclusive over Q: {eqs}')
        for p in exceptional:
            require(prove(eqs, p=p) == set(), f'inconclusive in characteristic {p}: {eqs}')
        primes.update(exceptional)
        cases['split'] += 1
    require(sum(cases.values()) == 243, 'wrong pairing count')
    print('243 systems:', dict(cases))
    print('Prime branches:', dict(sorted(primes.items())))
    print('Single-pair identities, even projectivities and negative controls passed.')


if __name__ == '__main__':
    main()
