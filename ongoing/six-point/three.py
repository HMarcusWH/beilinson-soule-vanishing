"""Decide support at most three over the algebraic closure, under Descent.md §6."""

import argparse
import json
from itertools import permutations
from pathlib import Path

from solve import Field, axpy, faces, parity, problem, record, solve
from verify import require, verify


def extension(base, degree):
    """Choose one field of size q^degree and an embedding of the given base."""
    for code in range(1, base.q**degree):
        if code % base.p == 0:
            continue
        try:
            f = Field(base.p, base.digits(code, degree*base.d) + [1])
        except ValueError:
            continue
        for root in range(f.q):
            try:
                embed = f.embed(base, root)
            except ValueError:
                continue
            return f, root, embed
    raise ArithmeticError("failed to construct an extension")


def extension_data(data, base):
    f, root, embed = extension(base, 2)
    lifted = dict(data, extension={"p": f.p, "modulus": list(f.f)}, root=root)
    points = set(range(f.q)) - {embed(i) for i in range(base.q)}
    return lifted, sorted(points)


def cone_options(o, row, coefficient, points):
    """Rows with four base points and one outside point use just 24 orderings."""
    t = (-1, 0, 1, *row)
    # For each face use the order (four base points, outside point).
    # All normalizations giving the smallest fourth coordinate must be retained.
    transforms = []
    for s, u in faces(t):
        candidates = []
        for perm in permutations(range(4)):
            v = tuple(u[i] for i in perm)
            candidates.append((o.coordinates(*v)[0], v, parity(perm)))
        a = min(c[0] for c in candidates)
        transforms.append((-s, a, [(v, sign) for k, v, sign in candidates if k == a]))
    options = {}
    for x in points:
        residual = {}
        for s, a, maps in transforms:
            pairs = [(o.coordinates(*v[:3], x)[0], sign) for v, sign in maps]
            b = min(v for v, _ in pairs)
            sign = sum({sign for v, sign in pairs if v == b})
            axpy(residual, coefficient*s*sign, {(a, b): 1})
        options[tuple(sorted(residual.items()))] = (coefficient, (x, *t))
    return options


def three_cones(data):
    """Look for three cones whose three base rows have already fixed their weights."""
    base = Field(**data["base"])
    lifted, points = extension_data(data, base)
    o, terms = problem(lifted)
    z = o.project(terms)
    require(len(z) == 3, "three base rows required")
    options = sorted((cone_options(o, k, c, points) for k, c in z.items()), key=len)
    left, middle, right = options
    for v, t in left.items():
        for w, u in middle.items():
            total = dict(v)
            axpy(total, 1, dict(w))
            opposite = tuple(sorted((k, -a) for k, a in total.items()))
            if opposite in right:
                cert = record(lifted, o, terms, [t, u, right[opposite]])
                verify(cert)
                return cert
    return None


def over_base(data, base):
    # The input flag 'extension' is irrelevant for the algebraic-closure question.
    return dict(base=data["base"], cycle=data["cycle"], extension=data["base"],
                root=base.p if base.d > 1 else (-base.f[0]) % base.p)


def decide(data):
    data = over_base(data, Field(**data["base"]))
    o, terms = problem(data)
    cert = solve(data, 3)
    if cert is not None:
        verify(cert)
        return cert
    if len(o.project(terms)) != 3:
        return None
    return three_cones(data)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", type=Path)
    cert = decide(json.loads(cli.parse_args().input.read_text()))
    if cert is None:
        raise SystemExit("Minimum exceeds three under the descent argument in Descent.md §6")
    print(json.dumps(cert, indent=2))
