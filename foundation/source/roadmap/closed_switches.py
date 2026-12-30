"""Audit the simultaneous marginal and exceptional-coordinate correction.

python -X utf8 -IB roadmap/closed_switches.py --engine ../RE2-alpha11
The optional --write stores an exact witness in a new file.
The optional --replay verifies a witness by direct row summation.
See CLOSED-SWITCHES.md for the geometry and the scope.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import permutations
import json
from pathlib import Path
import sys

from flint import fmpz_mat

if not __debug__:
    raise RuntimeError("Enable assertions")

sys.path.insert(0, str(Path(__file__).resolve().parent))
import elliptic_peak as peak
from split_fillings import engine

def tests():
    _, index, _ = peak.coordinates(peak.orbit())
    ones = [1]*6
    reasons = {}
    scores = {}
    count = 0

    def rank(*lst):
        return fmpz_mat([list(t) for t in lst]+[ones]).rank()-1

    for (q, x), (column, _) in index.items():
        total = sum(q[0], peak.ZERO)
        z = [a+a+a-total for a in x]
        v = [-sum(f) for f in z]
        score = 6*sum(t*t for t in v)+sum(v)**2
        assert scores.setdefault(column,score) == score
        d = []
        for i in range(3):
            a,b = [t for t in q[i] if t != x[i]]
            d.append(a-b)
        failure = []
        if rank(*z)<3:
            failure.append("sum")
        if min(rank(r) for r in d) == 0:
            failure.append("pair")
        # In a centered triple the axis at pair i from pair j is
        # x_j+x_i/2. Test the two axes at each distinguished pair.
        for i,j,k in permutations(range(3)):
            if rank(d[i], z[i]+z[j]+z[j])<2:
                failure.append("axis")
            count += 1
        failure = tuple(sorted(set(failure)))
        assert reasons.setdefault(column,failure)==failure
    print("ordered flags",len(index),"tested axes",count)
    p = Counter((scores[j],reasons[j]) for j in reasons)
    print("profile",sorted(p.items()))
    return reasons, scores

def entries(v):
    return [[j,str(x)] for j,x in sorted(v.items()) if x]

def audit(rows,rhs,certificate):
    assert set(certificate)=={"size","solution"}
    assert certificate["size"]==[len(rows),540]
    v = {j: Fraction(s) for j,s in certificate["solution"]}
    assert entries(v)==certificate["solution"]
    assert v and all(type(j) is int and 0<=j<540 for j in v)
    got = [sum(x*row[j] for j,x in v.items() if row[j]) for row in rows]
    assert got[:1080]==rhs[:1080], "two-slot marginal"
    assert got[1080:]==rhs[1080:], "exceptional coordinate"
    return len(v)

def run(args):
    reasons, scores = tests()
    rows,rhs = peak.inputs()
    assert len(rows)==len(rhs)==1095
    initial = next(iter(i for i,v in enumerate(rhs) if v))
    assert initial>=1080 and sum(map(abs,rhs))==1
    assert {r.index(1) for r in rows[1080:]}=={j for j,s in scores.items() if s==972}
    for j in sorted(reasons):
        if scores[j] == 0:
            rows.append([int(k==j) for k in range(540)])
            rhs.append(0)
    assert len(rows)==1140
    assert all(not reasons[j] for j,s in scores.items() if s not in (0,972))
    if args.replay:
        witness=json.loads(args.replay.read_bytes())
    else:
        check=engine(args.engine)
        cols=[{i:r[j] for i,r in enumerate(rows) if r[j]} for j in range(540)]
        target={initial:rhs[initial]}
        coeff=check["_solve"](cols,target)
        assert coeff is not None
        witness={"size":[len(rows),540],"solution":entries(coeff)}
        ranks = [check["rank"]([{i:v for i,v in c.items() if i<n} for c in cols])
                 for n in (1080,1095,1140)]
        assert ranks == [496,511,521]
        print("ranks",ranks)
    print("rows",len(rows),"terms",audit(rows,rhs,witness))
    wrong=json.loads(json.dumps(witness))
    wrong["solution"][0][1]=str(-Fraction(wrong["solution"][0][1]))
    try:
        audit(rows,rhs,wrong)
    except AssertionError as err:
        assert str(err)=="two-slot marginal"
        print("rejected reversed sign")
    else:
        raise AssertionError("incorrect sign accepted")
    if args.write:
        with args.write.open("x",encoding="utf-8",newline="\n") as out:
            out.write(json.dumps(witness,separators=(",",":"))+"\n")

if __name__=="__main__":
    opts=ArgumentParser(description=__doc__)
    opts.add_argument("--engine",type=Path,default=Path("../RE2-alpha11"))
    opts.add_argument("--replay",type=Path)
    opts.add_argument("--write",type=Path)
    run(opts.parse_args())
