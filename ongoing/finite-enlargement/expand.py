"""Materialize and check the two seven-word projective corrections.

Pass --out NEW_DIRECTORY to keep expanded JSON files. Otherwise the program
uses temporary files. For the compact certificates use verify_seven.py.
"""
from argparse import ArgumentParser
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1] / "contributions" / "finite-enlargement"


def expand(case, target):
    folder = BASE if case == "functions" else BASE/"rational"
    sys.path[:0] = [str(folder), str(BASE), str(HERE)]
    import raw
    from verify_seven import verify_manifest, Projective
    import direct

    verify_manifest()
    source = json.loads((folder/"square.json").read_bytes())
    proof = json.loads((HERE/(case+".json")).read_bytes())
    field = getattr(direct, case)
    Projective(field, source).upper(proof)
    points = [tuple(w) for w in source["points"]]
    table = {w: i for i, w in enumerate(points)}
    assert len(points) == len(table)
    assert list(raw.allslots) == source["slots"]
    old = len(source["R"])
    data = {}
    for i, terms in enumerate(source["Q"]):
        col = -1-i if i < old else i-old
        data[col] = {tuple(t): n for n, *t in terms}
        assert len(data[col]) == len(terms)

    @lru_cache(maxsize=400000)
    def act(shift, i):
        y = raw.nf(shift + points[i])
        value = table.setdefault(y, len(points))
        if value == len(points):
            points.append(y)
        return value

    def add(target_chain, chain, shift, scalar):
        for (u, v, w), m in chain.items():
            a = act(shift, u)
            b = act(shift, v)
            c = act(shift, w)
            assert a != b and b != c and a != c
            sign = -1 if ((a > b) + (a > c) + (b > c)) % 2 else 1
            key = tuple(sorted((a, b, c)))
            value = target_chain.get(key, 0) + sign*scalar*m
            if value:
                target_chain[key] = value
            elif key in target_chain:
                del target_chain[key]

    # D_j = sum n D_k g. On removing column j, add n*g*Q_j to Q_k.
    for j, terms in reversed(proof["steps"]):
        chain = data.pop(j)
        for k, n, word in terms:
            shift = raw.nf(tuple(raw.slot(i) for i in reversed(word)))
            add(data[k], chain, shift, n)

    order = [-i-1 for i in range(old)] + proof["keep"]
    assert set(order) == set(data)
    print(case, "terms after merging", sum(map(len, data.values())),
          "including", sum(len(data[j]) for j in proof["keep"]), "in the seven slots",
          flush=True)
    act.cache_clear()
    table.clear()
    # Keep every old point ID and append only the newly used points.
    original = len(source["points"])
    tail = sorted({i for chain in data.values() for tri in chain for i in tri if i >= original})
    remap = {i: original+j for j, i in enumerate(tail)}
    source["points"].extend([list(points[i]) for i in tail])
    points.clear()
    source["A"] = [source["A"][j] for j in proof["keep"]]
    source["Q"] = []
    for j in order:
        column = data.pop(j)
        source["Q"].append([[n, *(remap.get(i, i) for i in t)]
                            for t, n in sorted(column.items())])
    hits = sum(len(v)*sum(abs(i) == source["old"]+1 for i in w)
               for w, v in zip(source["R"]+source["A"], source["Q"], strict=True))
    print("new row contributions", hits, "boundary equations", len(order),
          "transport rows", len(source["slots"]), flush=True)
    encoded = json.dumps(source, separators=(",", ":"), sort_keys=True).encode()
    with target.open("xb") as out:
        out.write(encoded)
    print(case, "bytes", len(encoded), "sha256", hashlib.sha256(encoded).hexdigest(),
          flush=True)


def check(case, path):
    sys.path.insert(0, str(BASE))
    import direct
    # Use the original direct verifier unchanged, on the compressed word list.
    direct.run(path, getattr(direct, case))


def run(folder, cases):
    for case in cases:
        for phase in ("expand", "check"):
            subprocess.run([sys.executable, "-IB", str(Path(__file__).resolve()),
                            "--phase", phase, "--case", case, "--out", str(folder)],
                           check=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=["functions", "gaussian"])
    parser.add_argument("--out", type=Path)
    parser.add_argument("--phase", choices=["expand", "check"], help="internal phase")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Enable assertions")
    if args.phase:
        if not (args.out and args.case):
            raise SystemExit("--phase needs --out and --case")
        args.out.mkdir(exist_ok=True, parents=True)
        path = args.out/(args.case+"-seven.json")
        (expand if args.phase == "expand" else check)(args.case, path)
        return
    cases = [args.case] if args.case else ["functions", "gaussian"]
    if args.out:
        run(args.out, cases)
    else:
        with tempfile.TemporaryDirectory() as name:
            run(Path(name), cases)
    print("PASS all requested expanded corrections")


if __name__ == "__main__":
    main()
