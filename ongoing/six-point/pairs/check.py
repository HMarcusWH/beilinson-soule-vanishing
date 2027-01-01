"""Finite identities for Pairs.md, standard library only."""
import json
import sys
from itertools import combinations
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(HERE))

from short.check import one, x
from verify import Field, Frames, require, verify
from profiles import fields, dictionary, nullspace, primitive


def scale(p, n):
    return p.shift(0, 0, n)


def invariant(a, b):
    """Integer numerator and denominator for J(a/b)."""
    t = a*a - a*b + b*b
    return t*t*t, a*a*b*b*(a-b)*(a-b)


def pair_invariants(a, b, mod, value):
    """Compare sum and product over Z, including non-monic quadratic moduli.

    Pseudo-division by a polynomial of leading coefficient two inverts
    only two. The identities involving 2x²−3x+2 apply in odd characteristic.
    """
    def vanishes(p):
        (k, _), lead = max(mod.items())
        require(lead in (1, 2), "unexpected leading coefficient")
        while p:
            (j, _), c = max(p.items())
            if j < k:
                return False
            p = scale(p, lead) - mod.shift(j-k, 0, c)
        return True

    (n, d), (m, e) = invariant(*a), invariant(*b)
    return all(vanishes(scale(P, B) - scale(d*e, A))
               for P, (A, B) in zip((n*e + m*d, n*m), value, strict=True))


def symbolic():
    u = (x, one), (scale(one, 2)-x, one)
    w = (x-one, x*x), (scale(one, -1), x*(x-one))
    u_mod = x*x-scale(one, 2)
    u_value = ((19, 1), (343, 4))
    require(pair_invariants(*u, u_mod, u_value), 'U invariants')
    require(not pair_invariants(*u, u_mod, ((18, 1), (343, 4))), 'bad sum accepted')
    for mod, v, common in [
            (x*x-scale(x, 3)+one, ((169, 4), (6859, 16)), 93),
            (scale(x*x+one, 2)-scale(x, 3), ((49, 16), (343, 64)), 15)]:
        require(pair_invariants(*w, mod, v), 'W invariants')
        # Clear only powers of 2. Compare the odd part of the gcd.
        g = gcd(*(a*d-b*c for (a, b), (c, d) in zip(u_value, v, strict=True)))
        require(g and g // (g & -g) == common, 'wrong prime list')
    require(2197 - 4*343 == 3*5*5*11, 'harmonic arithmetic')


def rows(F, twist):
    """Recompute all allowed U and W orbits for the two exceptional fields."""
    f = Frames(F)
    U, W = set(), set()
    for a in range(2, F.q):
        if F.mul(a, a) == 2:
            b = F.mul(a, F.inv(F.add(a, 1)))
            t = (-1, 0, 1, b, F.sub(1, b))
            if F.q == 25:
                require(f.orbit(t) == ((2, 10), 1), "wrong U representative")
            U.add(tuple(sorted(f.collect(f.delete(t)).items())))
        if F.add(a, F.inv(a)) == twist:
            t = (-1, 0, 1, a, F.mul(F.sub(a, 1), F.inv(a)))
            if F.q == 25:
                require(f.orbit(t) == ((2, 5), 1), "wrong W representative")
            W.add(tuple(sorted(f.collect(f.delete(t)).items())))
    return U, W


def exceptions():
    f = Field(31)
    require(rows(f, 3) == ({(((4,), 2), ((5,), -2))}, {(((4,), 1), ((5,), 1))}),
            'characteristic 31')
    f = Field(5, (2, 0, 1))
    require(rows(f, f.mul(3, f.inv(2))) ==
            ({(((5,), 2), ((6,), -2))}, {(((5,), -1), ((6,), 1))}), 'characteristic 5')
    frame = Frames(f)
    chain = frame.collect(frame.delete((-1, 0, 1, 2, 3, 5)))
    require(chain == {(2, 5): 2, (2, 10): 1}, 'F25 filling')
    require(not frame.collect((s*c, t) for row, c in chain.items()
                              for s, t in frame.delete((-1, 0, 1, *row))), 'F25 cycle')
    require(frame.collect((s*(1 if row == (2, 5) else c), t)
                          for row, c in chain.items()
                          for s, t in frame.delete((-1, 0, 1, *row))),
            'altered coefficient accepted')
    certs = map(json.loads, (HERE / 'certificates.jsonl').read_text().splitlines())
    cert = next(c for c in certs if c['case'] == 'q25-n3')
    verify(cert)
    other = frame.collect((s, tuple(t)) for s, t in cert['cycle'])
    require(len(other) == 3 and len(cert['filling']) == 2, 'three-row example confused')


def survey():
    examples = {}
    for F in fields():
        p, lower, six = dictionary(F)
        for i, j in combinations(range(len(p)), 2):
            restricted = [(v[i], v[j]) for v in lower]
            for _, v in nullspace(restricted, 2):
                require(all(v), 'one-row cycle')
                target = [0]*len(p)
                target[i], target[j] = v
                require(primitive(target) in six, 'one-column filling missing')
                examples.setdefault(F.q, []).append(tuple(sorted(map(abs, v))))
    require(examples == {11: [(1, 5)], 16: [(1, 5)], 25: [(1, 2)], 31: [(1, 5)]},
            'wrong two-row examples')
    return dict(sorted(examples.items()))


if __name__ == '__main__':
    symbolic()
    exceptions()
    print('Quadratic identities, exceptional fields and two negative controls passed.')
    print('Two-row primitive coefficient magnitudes through q=32:', survey())
