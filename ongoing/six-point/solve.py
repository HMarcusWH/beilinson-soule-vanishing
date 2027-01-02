"""Exact support search on alternating PGL2-orbits."""

import argparse
import json
from fractions import Fraction
from itertools import permutations
from pathlib import Path

from field import Field


def parity(xs):
    return (-1)**sum(a > b for i, a in enumerate(xs) for b in xs[i+1:])


def axpy(out, c, v):
    for k, x in v.items():
        out[k] = out.get(k, 0) + c*x
        if not out[k]:
            del out[k]


def faces(t):
    for i in range(len(t)):
        yield (-1)**i, t[:i] + t[i+1:]


class Orbits:
    def __init__(self, field):
        self.F = field
        self.cache = {}
        self.neighbours = {}

    def bracket(self, x, y):
        if x == -1:
            return 1
        return self.F.neg(1) if y == -1 else self.F.sub(x, y)

    def coordinates(self, a, b, c, *rest):
        mul, inv, w = self.F.mul, self.F.inv, self.bracket
        scale = mul(w(c, a), inv(w(c, b)))
        return tuple(mul(scale, mul(w(t, b), inv(w(t, a)))) for t in rest)

    def orbit(self, t):
        xy = self.coordinates(*t)
        if xy not in self.cache:
            signs = {}
            for perm in permutations(range(len(t))):
                key = self.coordinates(*(t[i] for i in perm))
                signs.setdefault(key, set()).add(parity(perm))
            rep = min(signs)
            sign = sum(signs[rep])  # zero iff the stabilizer contains an odd element
            for key, parities in signs.items():
                self.cache[key] = (rep, sign * sum(parities))
        return self.cache[xy]

    def project(self, terms):
        v = {}
        for c, t in terms:
            k, s = self.orbit(t)
            axpy(v, c*s, {k: 1})
        return v

    def one_term(self, target):
        """Two distinct pentad rows recover a six-tuple up to a finite list."""
        first, second = sorted(target)[:2]
        t, u = (-1, 0, 1, *first), (-1, 0, 1, *second)
        images = {self.coordinates(*perm) for perm in permutations(u)}
        for i in range(5):
            common = t[:i] + t[i+1:]
            w, x = self.coordinates(*common, t[i])
            for v, y in sorted(images):
                if v == w and x != y:
                    candidate = (-1, 0, 1, w, x, y)
                    col = self.project(faces(candidate))
                    if col and direction(col)[0] == direction(target)[0]:
                        return [(Fraction(target[first], col[first]), candidate)]
        return None

    def columns_at(self, row):
        if row not in self.neighbours:
            t = (-1, 0, 1, *row)
            columns = {}
            for x in range(2, self.F.q):
                if x not in row:
                    col = self.project(faces(t + (x,)))
                    if row in col:
                        key, factor = direction(col)
                        columns[key] = (t + (x,), factor)
            self.neighbours[row] = columns
        return self.neighbours[row]


def direction(col):
    pivot = col[min(col)]
    return tuple(sorted((k, Fraction(x, pivot)) for k, x in col.items())), pivot


def span(target, columns):
    """Solve Ax=z or exhibit w with wA=0 and wz != 0, by row operations."""
    pivots = {}
    indices = set(target).union(*columns)
    for k in sorted(indices, key=lambda k: (sum(k in v for v in columns), k)):
        row = {i: Fraction(c[k]) for i, c in enumerate(columns) if k in c}
        rhs, w = Fraction(target.get(k, 0)), {k: Fraction(1)}
        while row:
            i = min(row)
            a = row[i]
            if i not in pivots:
                pivots[i] = ({j: x/a for j, x in row.items()}, rhs/a,
                             {j: x/a for j, x in w.items()})
                break
            v, b, u = pivots[i]
            axpy(row, -a, v)
            rhs -= a*b
            axpy(w, -a, u)
        if not row and rhs:
            return None, w
    x = [Fraction()] * len(columns)
    for i in sorted(pivots, reverse=True):
        v, b, _ = pivots[i]
        x[i] = b - sum(c*x[j] for j, c in v.items() if j != i)
    return x, None


def search(orbits, target, budget):
    """Depth-limited exhaustive branching on separating rows, modulo column scaling."""
    def visit(selected, forbidden, remaining):
        columns = [dict(k) for k in selected]
        solution, witness = span(target, columns)
        if solution is not None:
            return [(c/f, t) for c, (t, f) in zip(solution, selected.values()) if c]
        if remaining == 0 or len(set(target).difference(*columns)) > 6*remaining:
            return None
        candidates = {}
        for row in witness:
            candidates.update(orbits.columns_at(row))
        blocked = forbidden.copy()
        for key in sorted(candidates, key=lambda k: (-sum(r in target for r, _ in k), k)):
            if key in blocked or not sum(witness.get(r, 0)*a for r, a in key):
                continue
            result = visit({**selected, key: candidates[key]}, blocked, remaining-1)
            if result is not None:
                return result
            # Later siblings only need completions avoiding this direction.
            blocked.add(key)
        return None

    if not target:
        return []
    start = (len(target)+5)//6
    if budget and 2 <= len(target) <= 6:
        result = orbits.one_term(target)
        if result is not None:
            return result
        start = 2
    for m in range(start, budget+1):
        answer = visit({}, set(), m)
        if answer is not None:
            return answer
    return None


def problem(data):
    base = Field(**data["base"])
    ext = Field(**data["extension"])
    embed = ext.embed(base, data["root"])
    terms = []
    for c, t in data["cycle"]:
        if (type(c) is not int or abs(c) != 1 or len(t) != 5 or len(set(t)) != 5
                or any(type(x) is not int or (x != -1 and not base.valid(x)) for x in t)):
            raise ValueError("invalid signed pentad")
        terms.append((c, tuple(map(embed, t))))
    orbits = Orbits(ext)
    if orbits.project((s*c, u) for c, t in terms for s, u in faces(t)):
        raise ValueError("input has nonzero boundary")
    return orbits, terms


def solve(data, budget):
    if type(budget) is not int or budget < 0:
        raise ValueError("expected a nonnegative support budget")
    orbits, terms = problem(data)
    result = search(orbits, orbits.project(terms), budget)
    if result is None:
        return None
    return record(data, orbits, terms, result)


def record(data, orbits, terms, result):
    signed = terms + [(-c*s, u) for c, t in result for s, u in faces(t)]
    return dict(data, filling=[[str(c), list(t)] for c, t in result],
                partition=[[list(k), s] for k, s in (orbits.orbit(t) for _, t in signed)])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", type=Path)
    cli.add_argument("budget", type=int)
    cli.add_argument("--output", type=Path, help="write JSON to a new file instead of stdout")
    args = cli.parse_args()
    certificate = solve(json.loads(args.input.read_text(encoding="utf-8-sig")), args.budget)
    if certificate is None:
        raise SystemExit("No filling within budget in the specified finite field")
    result = json.dumps(certificate, indent=2)
    if args.output is None:
        print(result)
    else:
        try:
            with args.output.open("x", encoding="utf-8", newline="\n") as output:
                output.write(result + "\n")
        except FileExistsError:
            cli.error(f"choose a new path, {args.output} already exists")
