"""Exact checker for the witnessed bar chains in Stable.md. No search or minimization."""

from fractions import Fraction
from itertools import combinations

from field import Field


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def inverse(F, matrix):
    """Gauss-Jordan inversion also checks membership of GL."""
    n = len(matrix)
    a = [list(row + unit) for row, unit in zip(matrix, identity(n))]
    for j in range(n):
        k = next((i for i in range(j, n) if a[i][j]), None)
        if k is None:
            raise ValueError("singular matrix")
        a[j], a[k] = a[k], a[j]
        scale = F.inv(a[j][j])
        a[j] = [F.mul(x, scale) for x in a[j]]
        for i, row in enumerate(a):
            if i != j and row[j]:
                a[i] = [F.sub(x, F.mul(row[j], y)) for x, y in zip(row, a[j])]
    return tuple(tuple(row[n:]) for row in a)


def product(F, a, b):
    def dot(row, col):
        s = 0
        for x, y in zip(row, col):
            if x and y:
                s = F.add(s, F.mul(x, y))
        return s

    cols = list(zip(*b))
    return tuple(tuple(dot(row, col) for col in cols) for row in a)


def exterior(F, a):
    pairs = list(combinations(range(len(a)), 2))
    return tuple(tuple(F.sub(F.mul(a[i][k], a[j][l]), F.mul(a[i][l], a[j][k]))
                       for k, l in pairs) for i, j in pairs)


def pad(a, h):
    n = len(a)
    return tuple(row + (0,) * (h-n) for row in a) + identity(h)[n:]


def collect(terms):
    out = {}
    for c, t in terms:
        if type(c) not in (int, Fraction):
            raise ValueError("expected an integer or Fraction")
        out[t] = out.get(t, 0) + Fraction(c)
        if not out[t]:
            del out[t]
    return out


class Bar:
    def __init__(self, field, rank, pair=False):
        self.F, self.rank, self.pair = field, rank, pair
        self.unit = identity(rank)
        self.inverses = {}

    def matrix(self, a):
        a = tuple(tuple(row) for row in a)
        if len(a) != self.rank or any(len(row) != self.rank for row in a):
            raise ValueError("wrong matrix rank")
        if not all(self.F.valid(x) for row in a for x in row):
            raise ValueError("invalid field entry")
        self._inverse(a)
        return a

    def _inverse(self, a):
        if a not in self.inverses:
            self.inverses[a] = inverse(self.F, a)
        return self.inverses[a]

    def vertex(self, g):
        if self.pair:
            x, y = g
            return self.matrix(x), self.matrix(y)
        return self.matrix(g)

    def normalize(self, t):
        def right(x, a):
            return x if a == self.unit else product(self.F, x, self._inverse(a))

        if self.pair:
            a, b = t[0]
            return tuple((right(x, a), right(y, b)) for x, y in t)
        return tuple(right(x, t[0]) for x in t)

    def read(self, terms, degree):
        def simplex(t):
            if len(t) != degree+1:
                raise ValueError("wrong simplex length")
            return self.normalize(tuple(self.vertex(g) for g in t))

        return collect((c, simplex(t)) for c, t in terms)

    def boundary(self, chain):
        return collect(((-1)**i * c, self.normalize(t[:i]+t[i+1:]))
                       for t, c in chain.items() for i in range(len(t)))


def verify(n, base, z, a, b, u, *, multiple=1, extension=None, root=0):
    """Check all four equations. Each chain is an iterable of (coefficient, tuple)."""
    if type(n) is not int or n < 4 or n % 2:
        raise ValueError("expected an even degree at least four")
    if type(multiple) is not int or multiple < 1:
        raise ValueError("expected a positive integral multiple")
    h = n*(n-1)//2
    scalar = n - 2**(n//2-1)
    original, pairs, larger = Bar(base, n), Bar(base, n, True), Bar(base, h)
    z = original.read(z, n)
    if original.boundary(z):
        raise ValueError("z is not a cycle")
    a = pairs.read(a, n+1)
    unit = identity(n)
    diagonal = collect((c*s, tuple(f(g) for g in t)) for t, c in z.items()
                       for s, f in ((1, lambda g: (g, g)), (-1, lambda g: (g, unit)),
                                    (-1, lambda g: (unit, g))))
    if pairs.boundary(a) != diagonal:
        raise ValueError("wrong primitive witness a")
    b = larger.read(b, n+1)
    defect = collect((c*s, tuple(f(g) for g in t)) for t, c in z.items()
                     for s, f in ((1, lambda g: exterior(base, g)), (-scalar, lambda g: pad(g, h))))
    if larger.boundary(b) != defect:
        raise ValueError("wrong exterior witness b")

    target = z
    if extension is not None:
        embed = extension.embed(base, root)

        def lift(g):
            return tuple(tuple(map(embed, row)) for row in g)

        target = {tuple(map(lift, t)): c for t, c in z.items()}
    output = Bar(extension or base, n)
    u = output.read(u, n+1)
    if output.boundary(u) != {t: multiple*c for t, c in target.items()}:
        raise ValueError("wrong filling u")
    integral = all(c.denominator == 1 for v in (z, a, b, u) for c in v.values())
    costs = {"input_support": len(z)+len(a)+len(b), "output_support": len(u)}
    if integral:
        costs["input_mass"] = sum(abs(int(c)) for v in (z, a, b) for c in v.values())
        costs["output_mass"] = sum(abs(int(c)) for c in u.values())
    return costs


def example():
    """Permutation formulas independent of inversion, matrix products and minors."""
    I, A, B, C, D, E, H = (tuple(map(int, s)) for s in
                           ("0123", "1023", "0213", "0132", "1230", "3210", "2013"))

    def matrix(p):
        return tuple(tuple(int(i == j) for j in p) for i in range(len(p)))

    def wedge(p):
        pairs = list(combinations(range(4), 2))
        rows = [[0]*6 for _ in pairs]
        for j, (a, b) in enumerate(pairs):
            x, y = p[a], p[b]
            rows[pairs.index((min(x, y), max(x, y)))][j] = 1 if x < y else 2
        return tuple(map(tuple, rows))

    # ∂([I,A,B,C,D,E] - [I,A,B,C,D,H]). Last faces cancel. A is its own inverse.
    z, a, b, u = [], [], [], []
    for sign, last in ((1, E), (-1, H)):
        p = I, A, B, C, D, last
        t = tuple(map(matrix, p))
        shifted = (I,) + tuple(tuple(g[i] for i in A) for g in (B, C, D, last))
        for s, face in ((1, shifted), (-1, (I, B, C, D, last)), (1, (I, A, C, D, last)),
                        (-1, (I, A, B, D, last)), (1, (I, A, B, C, last))):
            z.append((sign*s, tuple(map(matrix, face))))
        a.extend([(sign, tuple(zip(t, t))), (-sign, tuple((g, t[0]) for g in t)),
                  (-sign, tuple((t[0], g) for g in t))])
        b.extend([(sign, tuple(map(wedge, p))),
                  (-2*sign, tuple(matrix(g+(4, 5)) for g in p))])
        # Every output tuple is right-translated by αI over F₉, α² = -1.
        u.append((3*sign, tuple(tuple(tuple(3*x for x in row) for row in g) for g in t)))
    return z, a, b, u


def self_test():
    F, E = Field(3), Field(3, (1, 0, 1))
    inputs = example()
    costs = verify(4, F, *inputs, multiple=3, extension=E)
    if costs != dict(input_support=20, output_support=2, input_mass=22, output_mass=6):
        raise AssertionError(costs)
    # Ten target rows force at least two columns of six faces, even over an extension.
    z, a, b, u = inputs
    reduced = [(c // 3, t) for c, t in u]
    if len(Bar(F, 4).read(z, 4)) != 10 or verify(4, F, z, a, b, reduced, extension=E) != dict(
            input_support=20, output_support=2, input_mass=22, output_mass=2):
        raise AssertionError("incorrect two-term witness")
    # The denominator and the integral multiple can be divisible by the characteristic.
    rational = [[(Fraction(c, 9 if i == 3 else 3), t) for c, t in v]
                for i, v in enumerate(inputs)]
    if verify(4, F, *rational, extension=E) != dict(input_support=20, output_support=2):
        raise AssertionError("incorrect rational cost")
    # Repeated vertices survive in the unnormalized chain space.
    bar = Bar(F, 4)
    t = (identity(4),)*5
    if bar.boundary(bar.read([(1, t)], 4)) != {t[1:]: 1}:
        raise AssertionError("degeneracies were discarded")
    for i, message in enumerate(("z is not a cycle", "wrong primitive witness a",
                                 "wrong exterior witness b", "wrong filling u")):
        bad = [v.copy() for v in inputs]
        c, t = bad[i][0]
        bad[i][0] = c+3, t
        try:
            verify(4, F, *bad, multiple=3, extension=E)
        except ValueError as exc:
            if str(exc) != message:
                raise
        else:
            raise AssertionError("accepted perturbation of " + "zabu"[i])
    print("degree 4, F3 to F9:", costs)
    print("D=1: ten target rows, two signed simplices, minimum support and mass both 2")
    print("rational rescaling and degeneracies checked, all four perturbations rejected")


if __name__ == "__main__":
    self_test()
