"""Verify the five-colour example for word traces and the diagram boundary."""

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
import sys
import tempfile

SAVED = Path(__file__).with_name("words.json")


def compact(data):
    return json.dumps(data, separators=(",", ":"), sort_keys=True)


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def sparse(columns, r):
    require(all(len(c) == r for c in columns), "bad shape")
    entries = sorted([i, j, str(v)] for j, c in enumerate(columns)
                     for i, v in enumerate(c) if v)
    return {"format": "encabulator/sparse-matrix-v1",
            "rows": r, "columns": len(columns), "entries": entries}


def verify(mat, solution, target):
    column, seen = [Q(0)]*mat["columns"], set()
    for j, v in solution:
        require(j not in seen and 0 <= j < len(column) and Q(v), "invalid sparse solution")
        column[j] = Q(v)
        seen.add(j)
    image = [Q(0)]*mat["rows"]
    for i, j, v in mat["entries"]:
        image[i] += Q(v)*column[j]
    require(image == target, "incorrect linear identity")
    return column


def transpose(M):
    return [list(z) for z in zip(*M)]


def zero(n, m):
    return [[0]*m for _ in range(n)]


def basis(n, j):
    return [int(i == j) for i in range(n)]


def eye(n):
    return [basis(n,j) for j in range(n)]


def scale(a, v):
    return [a*x for x in v]


def minus(u, v):
    return [a-b for a, b in zip(u, v, strict=True)]


def add(A, B):
    return [[a+b for a,b in zip(u,v,strict=True)] for u,v in zip(A,B,strict=True)]


def sub(A, B):
    return [minus(u,v) for u,v in zip(A,B,strict=True)]


def mul(A, B):
    Bt = transpose(B)
    require(len(A[0]) == len(B), "composition")
    return [[sum(x*y for x,y in zip(row,col) if x and y) for col in Bt] for row in A]


def flat(A):
    return [x for row in A for x in row]


def matrix(x, n):
    return [x[j:j+n] for j in range(0,len(x),n)]


def product(*matrices):
    P = matrices[0]
    for A in matrices[1:]:
        P = mul(P,A)
    return P


def inverse(A):
    n = len(A)
    W = [list(v)+basis(n,i) for i,v in enumerate(A)]
    for i in range(n):
        k = next(j for j in range(i,n) if W[j][i])
        W[i], W[k] = W[k], W[i]
        W[i] = scale(Q(1)/W[i][i], W[i])
        for j in range(n):
            if j != i and W[j][i]:
                W[j] = minus(W[j],scale(W[j][i],W[i]))
    B = [v[n:] for v in W]
    require(mul(A,B) == eye(n) == mul(B,A), "inverse")
    return B


def include(pivots, x):
    x = x[:]
    for i,u in pivots.items():
        if x[i]:
            x = minus(x, scale(x[i],u))
    if not any(x):
        return False
    i = next(i for i,v in enumerate(x) if v)
    pivots[i] = scale(Q(1)/x[i],x)
    return True


def projection(vectors,n):
    # Cut onto a complement, with prescribed kernel.
    piv, columns = {}, []
    for v in vectors:
        if include(piv,v):
            columns.append(v)
    m = len(columns)
    for v in eye(n):
        if include(piv,v):
            columns.append(v)
    D = transpose(columns)
    p = mul(transpose([[0]*n]*m+columns[m:]), inverse(D))
    require(mul(p,p) == p, "idempotent")
    for v in vectors:
        require(mul(p,transpose([v])) == zero(n,1), "missed kernel")
    return p


N, r = 5, 8
I = range(N)
old = eye(3)+[[1,1,1],[1,2,3]]
new = eye(3)+[[1,1,1],[1,3,7]]


def frame_rows(indices):
    # Unknowns are the nine homomorphism entries followed by one scale per line.
    rows = []
    for j,i in enumerate(indices):
        for a in range(3):
            row = [0]*(9+len(indices))
            row[3*a:3*a+3] = old[i]
            row[9+j] = -new[i][a]
            rows.append(row)
    return rows


def frame_system(indices, want):
    rows = frame_rows(indices)+[basis(13,9)]
    target = basis(13,12)

    def verify_projectivity(x):
        A = matrix(x[:9],3)
        require(A == want and all(x[9:]), "projectivity")
        inverse(A)
    return sparse(transpose(rows),13),target,verify_projectivity


def frame(j):
    indices = [i for i in I if i != j]
    rows = frame_rows(indices)+[basis(13,9)]
    x = transpose(inverse(rows))[-1]
    require(all(x[9:]), "line vanished")
    return matrix(x[:9],3)


def obstruction():
    rows = frame_rows(list(I))
    # A witness that the first scale is forced to vanish.
    return sparse(rows,14), basis(14,9), lambda x: require(
        mul([x],rows) == [basis(14,9)], "dual obstruction")


def diagram(j, changed):
    R = eye(r)
    for a,v in enumerate(frame(j)):
        R[a][:3] = v
    R[3+(j+1)%N][3+j] = 2 if changed and not j else 1
    # Mix the core and the cycle by two invertible operations at the target.
    # No marked target contains the e0 direction. Only M0 lacks e1.
    U = eye(r)
    U[0][3], U[1][3], U[2][3] = 1, j, j*j
    V = eye(r)
    V[4][1], V[4][2] = 1, -j
    return product(V,U,R)


def spaces(points):
    return [[points[i]+[0]*N] + [basis(r,3+j) for j in range(1,i+1)] for i in I]


def trace(A):
    return sum(row[j] for j,row in enumerate(A))


def vertices(A):
    # Use one return colour to form generators; a positive-word span suffices.
    dim = len(A[0])
    back = inverse(A[-1])
    gens = [mul(back,a) for a in A[:-1]]
    piv, queue, chosen = {}, [((),eye(dim))], []
    while queue and len(chosen)<dim*dim:
        word, M = queue.pop(0)
        if include(piv,flat(M)):
            chosen.append((word,M))
            for j,g in enumerate(gens):
                queue.append((word+(j,),mul(g,M)))
    return chosen


def compare(A,B):
    for w in [(0,1,2,3),(0,1,2,3,4),(0,1,2,3,0),(0,1,2,3,0,1)]:
        def evaluate(X):
            M = eye(r)
            for i in w:
                M = product(inverse(X[4]), X[i], M)
            return trace(M)
        if evaluate(A) != evaluate(B):
            return w, evaluate(A),evaluate(B)
    raise ValueError("no changed trace")


def full_algebra(A):
    chosen = vertices(A)
    require(len(chosen)==r*r, "proper word span")
    columns = [flat(M) for _,M in chosen]
    print(len(columns),"independent matrices through length",max(len(w) for w,_ in chosen))
    return sparse(columns,r*r),basis(r*r,3),lambda x: require(
        mul([x],columns)==[basis(r*r,3)],"matrix unit")


def test_arrows(A,B,L,M):
    projL = [projection(L[i],r) for i in I]
    projM = [projection(M[i],r) for i in I]
    for i in I:
        for j in I:
            if j == i:
                continue
            V = transpose(L[i])
            U = transpose(M[i])
            D = sub(B[j],A[j])
            require(not any(flat(product(projM[i],A[j],V))),"forward")
            require(not any(flat(product(projL[i],inverse(A[j]),U))),"return")
            require(not any(flat(mul(D,V))),"restriction")
            require(not any(flat(mul(projM[i],D))),"quotient")
    print("20 simultaneous filtration checks")


def close(A,B,i):
    # Recompute the least source space using one outward and one return pass.
    piv = {}
    keep = [j for j in I if i!=j]
    back = [inverse(a) for a in A]
    for j in keep:
        for v in transpose(mul(back[j],sub(B[j],A[j]))):
            include(piv,v)
    dims = [len(piv)]
    steps = [mul(back[m],A[j]) for j in keep for m in keep]
    while True:
        before = list(piv.values())
        for T in steps:
            for v in before:
                include(piv,flat(mul(T,transpose([v]))))
        if len(piv) == dims[-1]:
            break
        dims.append(len(piv))
    good = all(not any(flat(mul(sub(A[j],B[j]),transpose([v]))))
               for v in piv.values() for j in keep)
    return good,dims


def increment(blocks,a,b,X):
    key = a,b
    M = add(blocks[key],X) if key in blocks else X
    if any(flat(M)):
        blocks[key] = M
    elif key in blocks:
        del blocks[key]


def compose(P,Qm):
    blocks = {}
    for (a,b),A in P.items():
        for (c,d),B in Qm.items():
            if b==c:
                increment(blocks,a,d,mul(A,B))
    return blocks


def bit(s,i):
    return bool(s & (1<<i))


def charts(L):
    return [projection([x for i in I if bit(s,i) for x in L[i]],r)
            for s in range(1<<N)]


def extend(j,A,P,R):
    blocks = {}
    for s in range(len(P)):
        increment(blocks,s,s,A)
        increment(blocks,s,s & ~(1<<j),sub(mul(R[s],A),mul(A,P[s])))
    return blocks


def side(F,G,i):
    for s,t in set(F)|set(G):
        if bit(s,i) and not bit(t,i):
            require((s,t) not in F and (s,t) not in G,"side subspace")
        if bit(s,i) or not bit(t,i):
            require(F.get((s,t))==G.get((s,t)), "side action")


def cube(A,B,L,M):
    P, R = charts(L),charts(M)
    count = 1<<N
    require(P[0] == eye(r) == R[0],"injection")
    identity = {(s,s):eye(r) for s in range(count)}
    for j in I:
        F = extend(j,A[j],P,R)
        H = extend(j,inverse(A[j]),R,P)
        require(compose(H,F)==identity==compose(F,H),"cube inverse")
        G = F.copy()
        delta = sub(B[j],A[j])
        c = (count-1) ^ (1<<j)
        require(mul(delta,P[c])==delta, "source defect")
        for s in range(count):
            increment(G,s,c,mul(R[s],delta))
        # The correction lands in the second chart, leaving the quotient unchanged.
        # The invertible map B on the chart therefore also proves G invertible.
        for Z,X in ((F,A[j]),(G,B[j])):
            out = compose(Z,{(s,0):p for s,p in enumerate(P)})
            for s in range(count):
                require(out.get((s,0),zero(r,r))==mul(R[s],X), "old intertwining")
        for i in I:
            if i!=j:
                side(F,G,i)
        if j==0:
            bad = G.copy()
            increment(bad,0,0,eye(r))
            try:
                side(F,bad,1)
            except ValueError as ex:
                require(str(ex)=="side action","unexpected error")
            else:
                raise ValueError("side error accepted")
    print(count*r,"dimensional lift, both old restrictions and all side identities")


def lost_trace():
    # Two old arrows with trace difference 2^m - 1. In the first chart
    # every nonempty slot kills (1,1). The other chart has two distinct lines.
    P = [eye(2)]+[projection([[1,1]],2)]*3
    R = [eye(2),projection([[2,1]],2),projection([[1,1]],2),zero(2,2)]

    def dense(blocks):
        return [[blocks.get((i//2,j//2),zero(2,2))[i%2][j%2]
                 for j in range(8)] for i in range(8)]
    v = transpose([[1,1]+[0]*6])
    l = [[0]*6+[1,-1]]
    X = dense(extend(0,eye(2),P,R))
    Y = dense(extend(1,[[2,0],[0,1]],P,R))
    require(product(l,X,Y,v)==[[-1]] and product(l,Y,X,v)==[[2]],
            "cyclic discrepancy")
    require(product(l,inverse(X),Y,v)==[[1]], "old value")
    print("two-letter coefficient lift gives -1 and 2 on cyclic rotations")


def cycle_trace(A):
    back = inverse(A[-1])
    M = eye(len(A[0]))
    for X in A[:-1]:
        M = product(back,X,M)
    return trace(M)


def rotations(A,B):
    # The new entry is the *old* copy. The last index omits an old arrow.
    for j in range(len(A)):
        F = B[:j]+A[j:]
        G = B[:j+1]+A[j+1:]
        require(G[:j]+G[j+1:] == F[:j]+F[j+1:], "changed twice")
        for i in range(len(A)):
            X = [A[j]]+F[:i]+F[i+1:]
            Y = [A[j]]+G[:i]+G[i+1:]
            if i == j:
                require(X == Y, "omitted switch")
            else:
                yield i,X,Y


def test_small(A,B,L,M):
    sides = 0
    for i,X,Y in rotations(A,B):
        P = projection(M[i],r)
        U = transpose(L[i])
        for a,b in zip(X,Y,strict=True):
            require(not any(flat(product(P,a,U))), "switch action")
            require(not any(flat(mul(sub(b,a),U))), "switch restriction")
            require(not any(flat(mul(P,sub(b,a)))), "switch quotient")
        sides += 1
    require(sides == N*(N-1), "missing switches")
    print("rank 8 switch filling, 5 identical sides and", sides, "filtered sides")


def long_flags():
    count = 0
    for m in range(3,11):
        A,B = [eye(m) for _ in range(m)],[eye(m) for _ in range(m)]
        for j in range(m):
            B[j][(j+1)%m][j] = 1
        require(cycle_trace(A)==m and cycle_trace(B)==m-1,"long flag trace")
        for i in range(m):
            order = [(i+1+j)%m for j in range(m)]
            # A product with m-1 changes survives on the deleted list.
            M = eye(m)
            for j in order[:-1]:
                M = mul(sub(B[j],A[j]),M)
            require(M[i][order[0]] == 1, "shorter flag")
        for i,X,Y in rotations(A,B):
            order = [(i+1+j)%m for j in range(m)]
            for a in X+Y:
                require(all(a[order[s]][order[t]] == (s == t)
                            for s in range(m) for t in range(s,m)), "flag equality")
            count += 1
    print("flags of lengths 3 to 10,", count, "filtered switch sides")


def irreducible_faces():
    # The sign twist is conjugate on every proper sublist. Adjoining
    # the identity preserves those conjugacies on all five sides.
    A = [eye(5) for j in I]
    for j in I:
        A[j][(j+1)%5][j] = 1
        A[j][j][(j+1)%5] = 2
    B = [[v[:] for v in m] for m in A]
    B[0][0][1] = -2
    B[0][1][0] = -1
    require((cycle_trace(A),cycle_trace(B)) == (38,36), "sign twist")
    for i in I:
        s = eye(5)
        for a in range(1,i+1):
            s[a][a] = -1
        X = [A[j] for j in I if j!=i]
        Y = [B[j] for j in I if j!=i]
        for x,y in zip([eye(5)]+X,[eye(5)]+Y,strict=True):
            require(mul(s,x)==mul(y,s), "face conjugacy")
        span = vertices(X)
        require(len(span)==25 and max(len(w) for w,_ in span)==4, "proper face algebra")
    print("five irreducible faces of rank 5, conjugate after extension, traces 38 and 36")


def systems():
    lost_trace()
    long_flags()
    irreducible_faces()
    A,B = [[diagram(i,b) for i in I] for b in (False,True)]
    L,M = spaces(old),spaces(new)
    test_arrows(A,B,L,M)
    tests = [close(A,B,i) for i in I]
    require(all(g for g,_ in tests),"original pair rejected")
    print("reach dimensions", [seq for _,seq in tests])
    C = [[row[:] for row in m] for m in B]
    C[1][5][4] += 1
    require(not close(A,C,2)[0], "extra difference accepted")
    w,u,v = compare(A,B)
    require((w,u,v)==((0,1,2,3),Q(155,12),Q(143,12)), "word")
    print("loop",w,"returning on 4 gives traces",u,"and",v)
    cube(A,B,L,M)
    test_small(A,B,L,M)
    for j in I:
        yield "four-lines-"+str(j),frame_system([i for i in I if i!=j],frame(j))
    yield "five-lines-dual",obstruction()
    yield "first-algebra",full_algebra(A)
    yield "second-algebra",full_algebra(B)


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
    require(not update or (native and checker), "--update needs the RE2 binary and checker")
    stored = {} if update else json.loads(SAVED.read_text(encoding="utf-8"))
    results = {}
    with tempfile.TemporaryDirectory() as path:
        mat, rhs, cert = (Path(path)/name for name in ("mat.json","rhs.json","cert.json"))
        for label, (data, target, check) in systems():
            b = [str(x) for x in target]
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
            check(verify(data, x, target))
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
        require(results == stored, "local receipts differ")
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
    replay(args.native, args.checker, args.update)


if __name__ == "__main__":
    main()
