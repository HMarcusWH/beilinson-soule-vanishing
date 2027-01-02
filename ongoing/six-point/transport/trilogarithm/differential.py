"""Exact checks for the 22-term relation, its differential and specialization."""

import argparse
from collections import Counter, defaultdict
from random import Random
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
import sys
import tempfile

SAVED = Path(__file__).with_name("differential.json")


def compact(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


# A monomial consists of a sign and exponents of a,b,c,U,V,W.
# The symbols U,V,W stand for 1-a+ac, 1-b+ab and 1-c+bc.
class Mon(tuple):
    def __mul__(self, other):
        return Mon((self[0]*other[0], *(i+j for i,j in zip(self[1:],other[1:]))))

    def __neg__(self):
        return Mon((-self[0], *self[1:]))

    def inv(self):
        return Mon((self[0], *(-i for i in self[1:])))

    def __truediv__(self, other):
        return self*other.inv()


basis = [Mon((1,*(int(i==j) for j in range(6)))) for i in range(6)]
one = Mon((1,0,0,0,0,0,0))


def plus(x,y):
    z = Counter(x)
    z.update(y)
    return {i:j for i,j in z.items() if j}


def times(x,y):
    out = Counter()
    for (a,b,c),i in x.items():
        for (u,v,w),j in y.items():
            out[(a+u,b+v,c+w)] += i*j
    return {i:j for i,j in out.items() if j}


def is_zero(ms):
    # Clear all denominators, expand U,V,W, then collect integral coefficients.
    common = [min(0,min(s[i] for s in ms)) for i in range(1,7)]
    r = {}
    factors = [{tuple(x[1:4]):1} for x in basis[:3]]
    for i in range(3):
        factors.append({(0,0,0):1,tuple(basis[i][1:4]):-1,
                        tuple((basis[i]*basis[(i+2)%3])[1:4]):1})
    for mon in ms:
        pol = {(0,0,0):mon[0]}
        for f,exponent,mi in zip(factors,mon[1:],common):
            for _ in range(exponent-mi):
                pol = times(pol,f)
        r = plus(r,pol)
    return not r


def pentagon(x,y,z,w):
    require(x*z==y and is_zero([w,-y*w,-one,x]), (x,y,z,w))
    return [(1,x),(-1,y),(1,z),(-1,z*w),(1,w)]


def system():
    a,b,c,u,v,w = basis
    terms = [(1,-a*b*c)]
    columns = []
    for _ in range(3):
        terms += [(1,u),(1,u/(a*c)),(1,w/(u*b)),(-1,u/c),(1,-w*a/u),
                  (-1,w/(u*b*c)),(1,a)]
        columns += [
            pentagon(-a*b*c,-w*a/u,w/(u*b*c),u),
            pentagon(u,c,c/u,a),
            pentagon(w/(u*b),w/(b*c),u/c,v*c/u),
            pentagon(-w*a/u,(-u*b/v).inv(),v/(w*a*b),b),
        ]
        a,b,c,u,v,w = b,c,a,v,w,u
    index = {x:(i,1) for i,(_,x) in enumerate(terms)}
    index.update({x.inv():(i,-1) for i,(_,x) in enumerate(terms)})
    require(len(index)==44, "monomials collide up to inversion")
    entries = []
    for j,col in enumerate(columns):
        for s,mon in col:
            i,e = index[mon]
            entries.append([i,j,str(e*s)])
    require(len(set((i,j) for i,j,v in entries))==60,"repeated matrix entry")
    mat = {"format":"encabulator/sparse-matrix-v1",
           "rows":22,"columns":12,"entries":sorted(entries)}
    targets = [[s*x[i] for s,x in terms] for i in range(1,7)]
    # Independent rank calculation.
    pivots = {}
    for j in range(12):
        t = [Q(0)]*22
        for i,k,v in entries:
            if k==j:
                t[i] = Q(v)
        for i,x in enumerate(t):
            if t[i]==0:
                continue
            if i not in pivots:
                pivots[i] = [v/t[i] for v in t]
                break
            t = [v-t[i]*u for v,u in zip(t,pivots[i])]
    require(len(pivots)==9,"wrong column rank")
    return mat,targets


def verify(mat,solution,target):
    column = [Q(0)]*12
    seen = set()
    for j,v in solution:
        require(j not in seen and 0<=j<12 and Q(v)!=0, "bad sparse solution")
        column[j] = Q(v)
        seen.add(j)
    image = [Q(0)]*22
    for i,j,v in mat["entries"]:
        image[i] += Q(v)*column[j]
    require(image==target, image)


def short(i):
    # Order is A_a,B_a,C_a,D_a, A_b,...,D_c.
    j = (i%3)*4
    k = (j+4)%12
    return ([(k,1),(j+3,1),(k+1,-1)] if i<3 else
            [(j,1),(k,-1),(j+2,-1)])


# Leading terms of exact rational functions in one variable.
class Leading:
    def __init__(self,order,coefficient):
        self.order = order
        self.lc = Q(coefficient)
        require(self.lc!=0,"zero leading coefficient")

    def __mul__(self,other):
        return Leading(self.order + other.order, self.lc * other.lc)

    def __truediv__(self,other):
        return Leading(self.order - other.order, self.lc / other.lc)


def test_laurent(count=5000):
    # Evaluate a signed monomial directly on the six leading terms.
    a,b,c,u,v,w = basis
    monomials = [(1,-a*b*c)]
    for _ in range(3):
        monomials += [(1,u),(1,u/(a*c)),(1,w/(u*b)),(-1,u/c),(1,-w*a/u),
                      (-1,w/(u*b*c)),(1,a)]
        a,b,c,u,v,w = b,c,a,v,w,u
    rng = Random(260623863)
    done = 0
    cancellations = 0
    while done < count:
        polynomials = []
        for j in range(3):
            p = Counter()
            for h in range(rng.randint(1,4)):
                p[rng.randint(-3,4)] += rng.choice([-3,-2,-1,-1,1,1,2,3])
            polynomials.append({i:x for i,x in p.items() if x})
        if not all(polynomials):
            continue
        cancel = False
        for j in range(3):
            p,r = polynomials[j],polynomials[(j+2)%3]
            q = Counter({0:1})
            q.subtract(p)
            for i,x in p.items():
                for h,y in r.items():
                    q[i+h] += x*y
            out = {i:x for i,x in q.items() if x}
            polynomials.append(out)
            if out and min(out)>min(0,min(p),min(p)+min(r)):
                cancel = True
        if not all(polynomials):
            continue
        data = [Leading(min(p),p[min(p)]) for p in polynomials]
        if all(s.order==0 for s in data):
            continue
        residue = defaultdict(int)
        residue[Q(1)] = -3
        for s,mon in monomials:
            t = Leading(0,mon[0])
            for i,e in enumerate(mon[1:]):
                for _ in range(abs(e)):
                    t = t*data[i] if e>0 else t/data[i]
            if t.order==0:
                residue[min(t.lc,1/t.lc)] += s
        # Quotient by inversion and the three-term distribution.
        for x in sorted(list(residue)):
            if x==1 or not residue[x]:
                continue
            orbit = [min(y,1/y) for y in (x,1-x,1-1/x)]
            n = Q(residue[x],orbit.count(x))
            for y in orbit:
                residue[y] -= n
            residue[Q(1)] += n
        require(not any(residue.values()), (polynomials,dict(residue)))
        done += 1
        cancellations += cancel
    require(cancellations>50,"too few leading-term cancellations")
    print("singular specializations",done,"with leading-term cancellation",cancellations)


def run(args, reject=False):
    p = subprocess.run(args, text=True, capture_output=True, timeout=60, check=False)
    require(p.returncode == int(reject), (p.returncode, p.stdout, p.stderr))
    info = json.loads(p.stdout)
    if reject:
        require(info["kind"] == "certificate_rejected" and "differs" in info["error"], info)
    else:
        require(info["checked"] is True, info)
    return info


def replay(native, checker, update):
    require(not update or native, "--update needs the RE2 binary")
    stored = {} if update else json.loads(SAVED.read_text(encoding="utf-8"))
    results = {}
    with tempfile.TemporaryDirectory() as path:
        mat, rhs, cert = (Path(path)/name for name in ("mat.json","rhs.json","cert.json"))
        data, targets = system()
        print("12 symbolic five-term columns of rank 9")
        for i,label in enumerate("abcUVW"):
            verify(data,short(i),targets[i])
            b = [str(x) for x in targets[i]]
            mat.write_text(compact(data), encoding="utf-8")
            rhs.write_text(compact(b), encoding="utf-8")
            if native:
                run([native,"solve",mat,rhs,"--out",cert])
                rec = json.loads(cert.read_text(encoding="utf-8"))
            else:
                rec = stored[label]
                cert.write_text(compact(rec), encoding="utf-8")
            require(rec["kind"] == "solve", label)
            x = rec["certificate"]["solution"]
            verify(data,x,targets[i])
            if checker:
                command = [sys.executable,"-IB",checker,cert,mat,rhs]
                require(run(command)["replay"]["verdict"] == "solution", label)
                bad = json.loads(compact(rec))
                lead = bad["certificate"]["solution"][0]
                lead[1] = str(-Q(lead[1]))
                cert.write_text(compact(bad), encoding="utf-8")
                run(command, True)
            results[label] = rec
            print(label, data["rows"], "rows,", data["columns"], "columns")
    if update:
        SAVED.write_text(compact(results)+"\n", encoding="utf-8", newline="\n")
    else:
        require(results == stored, "differential receipts differ")
    if native:
        print(len(results), "RE2 native solves regenerated")
    if checker:
        print(len(results), "independent replays and", len(results), "sign errors rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native",type=Path)
    parser.add_argument("--checker",type=Path)
    parser.add_argument("--update", action="store_true")
    args = parser.parse_args()
    test_laurent()
    replay(args.native, args.checker, args.update)


if __name__ == "__main__":
    main()
