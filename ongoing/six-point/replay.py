"""Reproduce the exact profiles and compare independently normalized certificates."""
import argparse
from copy import deepcopy
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from closure import Incomplete, bounded, degree_bound
from profiles import EXPECTED, cover_test, dictionary, fields, profile, reduce_rows
from solve import Field, Orbits, faces, problem, record, solve, span
from verify import Frames, require, verify
from three import cone_options, decide, extension, extension_data


def spec(f):
    return {"p": f.p, "modulus": list(f.f)}


def input_data(f, rows, vector):
    terms = [[1 if c > 0 else -1, [-1, 0, 1, *r]]
             for r, c in zip(rows, vector, strict=True) for _ in range(abs(c))]
    return dict(base=spec(f), extension=spec(f), root=f.p if f.d > 1 else 0, cycle=terms)


def examples():
    # Keep one maximal witness at every jump, including jumps by two.
    for f in sorted(fields(), key=lambda k: k.q):
        bounds = [0, 0] + EXPECTED[f.q]
        rows, changes = profile(f, *bounds[-2:])
        require([n for n, _ in changes] == EXPECTED[f.q], "profile mismatch")
        print(f.q, len(rows), bounds[2:], flush=True)
        for n, v in dict(changes).items():
            m = sum(b <= n for b in bounds[2:])
            cert = solve(input_data(f, rows, v), m)
            require(cert is not None and len(cert["filling"]) == m, "wrong minimum")
            verify(cert)
            yield f"q{f.q}-n{n}", cert


def obstruction():
    """The finite part of the 41-element counterexample in Descent.md."""
    f = Field(41)
    rows, lower, six = dictionary(f)
    require((len(rows), len(six), len(reduce_rows(six))) == (17, 48, 11), "wrong ranks")
    cover_test(lower, six, len(rows), 3)  # t = 1,2
    target = {(2, 17): 5, (3, 7): 10, (6, 7): -2}
    v = tuple(target.get(row, 0) for row in rows)
    # Check every triple over Q. Padding a shorter list is harmless.
    for triple in combinations(six, 3):
        require(len(reduce_rows(triple + (v,))) > len(reduce_rows(triple)), "short base solution")
    frame = Frames(f)
    p = (-1, 0, 1, 6, 7)
    d = frame.collect(frame.delete(p))
    require(len(d) == 1 and abs(next(iter(d.values()))) == 5, "not a fivefold row")
    cert = solve(input_data(f, rows, v), 4)
    require(cert is not None and len(cert["filling"]) == 4, "four-column witness")
    verify(cert)
    return cert


def lift():
    # A deliberately nonminimal certificate: cone every deletion face at α in F121.
    f = Field(11)
    t = (-1, 0, 1, 2, 3, 9)
    data = dict(base=spec(f), extension=spec(Field(11, [1, 0, 1])), root=0,
                cycle=[[s, list(u)] for s, u in faces(t)])
    o, terms = problem(data)
    cert = record(data, o, terms, [(s, (11, *u)) for s, u in terms])
    verify(cert)
    return cert


def reject(data, message):
    try:
        verify(data)
    except ValueError as exc:
        require(message in str(exc), f"unexpected failure {exc}")
        return
    raise AssertionError(f"accepted invalid certificate ({message})")


def controls(cases):
    # This boundary costs one even though a common chart distribution is costly.
    t = (-1, 0, 1, 3, 8, 27)
    f = Field(65537)
    data = dict(base=spec(f), extension=spec(f), root=0,
                cycle=[[s, list(u)] for s, u in faces(t)])
    chart = solve(data, 1)
    verify(chart)
    require(len(chart["filling"]) == 1, "chart did not close in one step")
    data["cycle"] += [[-c, u] for c, u in data["cycle"]]
    require(solve(data, 0)["filling"] == [], "opposite copies")

    # Compare the specialized four-base-point orbit test to full normalization.
    for name in ("q19-n4", "q25-n3"):
        lifted, outside = extension_data(cases[name], Field(**cases[name]["base"]))
        o, terms = problem(lifted)
        for k, c in o.project(terms).items():
            # Within a row, equality of vectors is independent of basis choices.
            sample = outside[:10] + outside[-10:]
            opts = cone_options(o, k, c, sample)
            columns = set()
            for a in sample:
                v = o.project(faces((a, -1, 0, 1, *k)))
                columns.add(tuple(sorted(v.items())))
            require(len(columns) == len(opts), "foreign orbit mismatch")
    require(decide(cases["q41-n17"]) is None, "false short solution")
    require(len(decide(cases["q23-n12"])["filling"]) == 3, "missed three-term solution")

    test = cases["q25-n3"]
    sample = Path(__file__).with_name("example-25.json")
    expected = {key: test[key] for key in ("base", "extension", "root", "cycle")}
    require(json.loads(sample.read_text(encoding="utf-8")) == expected, "guide example changed")
    require(solve(test, 1) is None, "false one-term solution")
    for key, reason in [("filling", "nonzero full residual"), ("partition", "wrong signed"),
                        ("cycle", "repeated point"), ("root", "not a root")]:
        bad = deepcopy(test)
        if key == "filling":
            bad[key][0][0] = "11/2"  # same as 1/2 if reduced modulo five
        elif key == "partition":
            bad[key][0][1] *= -1
        elif key == "cycle":
            bad[key][0][1][0] = 0
        else:
            bad[key] = 0
        reject(bad, reason)
    bad = deepcopy(cases["q11-extension"])
    bad["filling"].pop()
    bad["partition"] = bad["partition"][:-6]
    reject(bad, "nonzero full residual")
    try:
        Field(5, (4, 0, 1))
    except ValueError:
        pass
    else:
        raise AssertionError("reducible modulus")
    require(degree_bound(41, 4) == 3*4**4, "incorrect extension bound")
    require(bounded(cases["q29-n25"], 4, 1) is None, "small-field descent")
    require(len(bounded(test, 2)["filling"]) == 2, "closure witness")
    try:
        bounded(cases["q41-n17"], 3, 1)
    except Incomplete:
        pass
    else:
        raise AssertionError("degree cap mistaken for a proof")
    base = Field(2, [1, 1, 1])
    cubic, root, _ = extension(base, 3)
    require(cubic.q == 64 and cubic.embed(base, root)(2) == root, "cubic embedding")
    # A proposed solution on the old row alone fails on the new row.
    x, w = span({0: 1}, [{0: 1, 1: 1}])
    require(x is None and w[0] and w[0]+w[1] == 0, "missing separating row")
    x, _ = span({0: 1}, [{0: 1, 1: 1}, {0: 1, 1: -1}])
    require(x == [Fraction(1, 2)]*2, "joint cancellation")
    o = Orbits(Field(5))
    require(o.orbit((-1, 0, 1, 2, 3))[1] == 0, "odd stabilizer")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write JSONL to a fresh path instead of comparing")
    args = parser.parse_args()
    require(sorted(EXPECTED) == sorted(f.q for f in fields()), "missing field")
    cases = dict(examples())
    cases["q41-n17"] = obstruction()
    cases["q11-extension"] = lift()
    controls(cases)
    lines = "".join(json.dumps(dict(case=k, **c), separators=(",", ":"))+"\n"
                    for k, c in cases.items())
    if args.output is not None:
        with args.output.open("x", encoding="utf-8", newline="") as output:
            output.write(lines)
    else:
        saved = Path(__file__).with_name("certificates.jsonl").read_text(encoding="utf-8")
        require(lines == saved, "fixture mismatch")
    print(f"PASS {len(cases)} signed certificates, chart and negative controls")
