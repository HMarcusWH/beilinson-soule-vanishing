"""Finite decision procedure for a fixed support budget, using the bound in Forest §4."""

import argparse
import json
from pathlib import Path

from profiles import cover_test, dictionary, reduce_rows
from solve import Field, problem, solve
from three import extension, over_base, three_cones
from verify import require, verify


def degree_bound(q, m):
    """Least r with q^r > (5m+2)4^m, times 4^m. Use integer arithmetic."""
    require(q >= 2 and m >= 1, "invalid field size or budget")
    delta = 4**m
    r, size = 1, q
    while size <= (5*m + 2)*delta:
        size *= q
        r += 1
    return r*delta


def bounded(data, budget, degree_limit=None):
    """Return a certificate, None for exclusion, or raise Incomplete if capped."""
    require(type(budget) is int and budget >= 0, "negative support budget")
    require(degree_limit is None or (type(degree_limit) is int and degree_limit >= 1),
            "invalid degree limit")
    base = Field(**data["base"])
    source = over_base(data, base)
    o, terms = problem(source)
    rows = len(o.project(terms))
    if rows > 6*budget:
        return None
    cert = solve(source, budget)
    if cert is not None:
        verify(cert)
        return cert
    if budget <= 2 or (budget == 3 and rows != 3):
        return None  # Descent §6
    if base.q <= 32:
        pentads, lower, six = dictionary(base)
        cover_test(lower, six, len(pentads), len(reduce_rows(six)))
        return None  # Descent §1, checked for this field
    if budget == 3:
        if degree_limit == 1:
            raise Incomplete("the quadratic test is still needed")
        return three_cones(source)

    bound = degree_bound(base.q, budget)
    last = bound if degree_limit is None else min(bound, degree_limit)
    for degree in range(2, last+1):
        field, root, _ = extension(base, degree)
        lifted = dict(source, extension=dict(p=field.p, modulus=list(field.f)), root=root)
        cert = solve(lifted, budget)
        if cert is not None:
            verify(cert)
            return cert
    if last < bound:
        raise Incomplete(f"checked through degree {last} of {bound}")
    return None


class Incomplete(Exception):
    """No conclusion outside the searched fields."""


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("input", type=Path)
    cli.add_argument("budget", type=int)
    cli.add_argument("--degree-limit", type=int,
                     help="limit the extension degree (recommended for budgets above three)")
    args = cli.parse_args()
    try:
        witness = bounded(json.loads(args.input.read_text()), args.budget, args.degree_limit)
    except Incomplete as exc:
        cli.exit(2, f"Inconclusive: {exc}\n")
    except (OSError, KeyError, ValueError, TypeError) as exc:
        cli.error(f"invalid input: {exc}")
    if witness is None:
        cli.exit(3, "No solution in budget under the descent and extension bounds.\n")
    print(json.dumps(witness, indent=2))
