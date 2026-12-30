"""Exact reduction for the five-pencil control in MIXED-LIFTS.md.

Run python -X utf8 -IB roadmap/mixed_curve.py.  The integer labels are
reductions of algebraic points at a specified good prime.  Distinct
reductions certify distinct characteristic-zero labels, never equality.
The construction and the pencil identities lift as explained in the note.
"""
from functools import cache
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("Enable assertions")

P = 1000009183
ROOTS = ((85469387, 226954869, 687584927), (206841014, 873630242, 919547110),
         (589915196, 633047540, 777055630), (305070665, 827489415, 867458286))
VALUES = (2, 3, 4, 6)
I = tuple(range(5))
O = (-1, -1)


def prime(p):
    return p > 1 and all(p % j for j in range(2, isqrt(p) + 1))


def arithmetic():
    assert prime(P) and P % 4 == 3 and P % 23
    ds = []
    for c, p, q, row in zip(VALUES, (7, 7, 5, 5), (13, 13, 29, 29), ROOTS, strict=True):
        f = lambda x: x**3-x+1-c*c
        d = 4-27*(1-c*c)**2
        assert not any(f(j) == 0 for j in range(-36, 37))
        assert d % P and len(set(row)) == 3 and all(f(j) % P == 0 for j in row)

        def order(r):
            assert prime(r) and 23 % r and d % r and any(f(i) % r == 0 for i in range(r))
            return 1+sum((x**3-x+1-y*y) % r == 0 for x in range(r) for y in range(r))
        a, b = order(p), order(q)
        assert gcd(p*a, q*b) == 1
        ds.append(d)
    for i, r in enumerate((239, 431, 467, 33071)):
        assert prime(r) and ds[i] % (r*r) and [j for j, d in enumerate(ds) if d % r == 0] == [i]
    return ds


def inv(a):
    return pow(a, -1, P)


def neg(A):
    return A if A == O else (A[0], -A[1] % P)


@cache
def add(A, B):
    if A == O:
        return B
    if B == O:
        return A
    if A == neg(B):
        return O
    x, y = A
    u, v = B
    h = ((3*x*x-1)*inv(2*y) if A == B else (y-v)*inv(x-u)) % P
    z = (h*h-x-u) % P
    return z, (h*(x-z)-y) % P


def sub(A, B):
    return add(A, neg(B))


def total(points):
    a = O
    for b in points:
        a = add(a, b)
    return a


def mul(n, a):
    return total([a]*n)


def on_curve(a):
    if a == O:
        return True
    x, y = a
    return (x**3-x+1-y*y) % P == 0


def sqrt(a):
    b = pow(a, (P+1)//4, P)
    return b if (b*b-a) % P == 0 else None


# In |2O + m| use the affine graph h=(y+y_m)/(x-x_m).
# For m=O use the ordinary plane cubic.
def h(m, a):
    x, y = a
    if m == O:
        return y
    u, v = m
    return (y+v)*inv(x-u) % P


def section(m, row):
    a, b = row[:2]
    A = (h(m, a)-h(m, b))*inv(a[0]-b[0]) % P
    B = (h(m, a)-A*a[0]) % P
    assert all((h(m, z)-A*z[0]-B) % P == 0 for z in row)
    return A, B


def pencil(m, rows):
    assert all(len(set(r)) == 3 and total(r) == m and O not in r and
               all(map(on_curve, r)) for r in rows)
    assert len(set().union(*rows)) == 3*len(rows)
    lines = [section(m, r) for r in rows]
    (a, b), (u, v) = lines[:2]
    assert len(set(lines)) == len(rows)
    assert all(((c-a)*(v-b)-(d-b)*(u-a)) % P == 0 for c, d in lines)
    return True


def residual(m, rows, t, *, trace=False):
    """Given two sections and a point, divide the new section by its known roots."""
    (a, b), (u, v) = (section(m, r) for r in rows[:2])
    x = t[0]
    k = (h(m, t)-a*x-b)*inv((u-a)*x+v-b) % P
    A, B = (a+k*(u-a)) % P, (b+k*(v-b)) % P
    if m == O:
        # x^3 - x + 1 - (A*x+B)^2
        coeff = [1, -A*A, -1-2*A*B, 1-B*B]
        roots = [x]
        y = lambda z: (A*z+B) % P
    else:
        u, v = m
        D, E = B-A*u, -B*u-v
        # x^3 - x + 1 - (A*x^2 + D*x + E)^2
        coeff = [-A*A, 1-2*A*D, -D*D-2*A*E, -1-2*D*E, 1-E*E]
        roots = [u, x]
        y = lambda z: (A*z*z+D*z+E) % P
    for r in roots:
        for i in range(1, len(coeff)):
            coeff[i] = (coeff[i]+r*coeff[i-1]) % P
        assert coeff.pop() == 0
    a, b, c = coeff
    d = sqrt(b*b-4*a*c)
    if trace:
        assert d != 0 and a % P and m != O and roots[0] != roots[-1]
        if d is None:
            # Write X0 = h0+i*h1, Y0 = k0+i*k1 with i^2=-1.
            # Encode each point by its trace and anti-trace. The latter
            # has coordinates (x,i*y) and is stored as (-x,y) on the twist.
            r = sub(m, t)
            h0 = -b*inv(2*a) % P
            h1 = sqrt(4*a*c-b*b)*inv(2*a) % P
            k0 = (A*(h0*h0-h1*h1)+D*h0+E) % P
            k1 = ((2*A*h0+D)*h1) % P
            assert (k0*k0-k1*k1-h0**3+3*h0*h1*h1+h0-1) % P == 0
            assert (2*k0*k1-3*h0*h0*h1+h1**3+h1) % P == 0
            # Subtract the conjugate by the chord formula.
            g = -k0*inv(h1) % P
            xx = (-g*g-2*h0) % P
            yy = (g*(h0-xx)-k1) % P
            assert (g*h1+k0) % P == 0 and (yy*yy+xx**3-xx+1) % P == 0
            u0 = (-xx % P, yy)
            assert on_curve(r) and u0 != neg(u0)
            return (r, u0), (r, neg(u0))
    if d is None or d == 0 or a % P == 0:
        return None
    pair = tuple((z, y(z)) for z in (((-b+w)*inv(2*a)) % P for w in (d, -d)))
    assert add(t, total(pair)) == m and all(map(on_curve, pair))
    return tuple((add(r, r), O) for r in pair) if trace else pair


def complete(pairs, m):
    return tuple(r+(sub(m, total(r)),) for r in pairs)


def initial(slots):
    fibres = tuple(tuple((x, c) for x in rs) for c, rs in zip(VALUES, ROOTS, strict=True))
    assert pencil(O, fibres)
    X = tuple(r[:i]+r[i+1:] for i, r in zip(slots, fibres, strict=True))
    p = tuple(map(total, X))
    M = total(p)
    assert all(q != M for q in p)
    m = sub(M, p[3])
    first = complete(X[:3], m)
    assert pencil(m, first)
    V = residual(m, first, fibres[3][slots[3]])
    if V is None:
        return None
    assert total(V) == M
    return X+(V,), M


def config(X, M, t):
    p = tuple(map(total, X))
    Y = []
    for i, q in enumerate(p):
        m = sub(M, q)
        rows = complete(X[:i]+X[i+1:], m)
        assert pencil(m, rows)
        pair = residual(m, rows, t)
        if pair is None:
            return None
        Y.append(pair)
    return tuple(Y)


def even(s):
    return s.bit_count() % 2 == 0


def flip(s, i):
    return s ^ (1 << i)


def choose(s, X, Y):
    return tuple((Y if s >> i & 1 else X)[i] for i in I)


def atlas(X, M, Y, t):
    # even s -> pentad, odd s -> five marked fibres at one pencil
    p = tuple(map(total, X))
    assert len(set().union(*(X+Y))) == 20
    assert all(add(a, total(b)) == sub(M, t) for a, b in zip(p, Y, strict=True))
    raw = {}
    for s in range(32):
        pairs = choose(s, X, Y)
        assert len(set(map(total, pairs))) == 5
        a = sub(add(M, mul((s.bit_count()-int(not even(s)))//2, sub(M, t))),
                total(p[i] for i in I if s >> i & 1))
        if even(s):
            assert total(map(total, pairs)) == add(a, a)
        else:
            assert pencil(a, complete(pairs, a))
        raw[s] = a, pairs
    for s in range(0, 32):
        if even(s):
            a, pairs = raw[s]
            for i in I:
                assert raw[flip(s, i)][0] == sub(a, total(pairs[i]))
    return raw

def example():
    assert arithmetic() == [-239, -1724, -6071, -33071]
    X, M = initial((0, 0, 0, 0))
    t = (131, 470250014)
    assert on_curve(t) and t[1]
    Y = config(X, M, t)
    # The pairs and their point classes have no accidental coincidences.
    assert len(set(map(total, X+Y))) == 10
    return atlas(X, M, Y, t)


if __name__ == "__main__":
    print(arithmetic(), len(example()), "masks")
