"""Reconstruct the signed incidence graph from every exterior and interior row.

python -X utf8 -IB roadmap/pencil_network.py
Use --out NEW_FILE to retain the change of variables, 20 paths, 32 cuts,
potentials, row numbers and orientations. All calculations are integral or rational.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, permutations, product
import json
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions")

A = runpy.run_path(str(Path(__file__).with_name("alpha11_panels.py")))
idx = range(5)


def coord(j):
    t, i = map(int, j[1:].split("."))
    return t, i, t ^ (1 << i)


def x(t):
    return 0 if t.bit_count()==1 else t


def y(t,i):
    return 32 + 5*t+i


def decode():
    raw = A["equations"]()
    C,L,M,b,rows = raw
    source = ["origin"]+list(M)
    form = {0:{"origin":1}}
    for j in L:
        form[int(j[1:])] = {j:1}
    flags = defaultdict(list)
    for j in C:
        t,i,m = coord(j)
        assert m!=0
        flags[m].append(y(t,i))
        form[y(t,i)] = {j:(-1)**i}
        if x(t):
            form[y(t,i)]["L"+str(t)] = 1
    assert len(form)==len(source)==87 and len(flags)==15
    wanted = Counter()
    for j in C:
        t,i,m = coord(j)
        wanted[tuple(sorted([x(t),y(t,i)]))] += 4
    for group in flags.values():
        assert len(set(group))==5
        for edge in combinations(sorted(group),2):
            wanted[edge] += 1
    edges = []
    raw_rows = []
    for k in rows:
        cc = [j for j in C if M[j].get(k)]
        assert len(cc) in [1,2]
        f = [y(*coord(j)[:2]) for j in cc]
        if len(f)==1:
            f.append(x(coord(cc[0])[0]))
        v,w = sorted(f)
        row = [-b.get(k,0)]+[M[j].get(k,0) for j in M]
        vec = [form[v].get(j,0)-form[w].get(j,0) for j in source]
        sign = next(s for s in (1,-1) if row==[s*a for a in vec])
        edges.append([v,w,sign])
        raw_rows.append(row)
    assert Counter((v,w) for v,w,_ in edges)==wanted
    return raw, dict(columns=source, forms=form, edges=edges), raw_rows


def routes(edges, origin):
    adj = defaultdict(list)
    for i,(v,w,s) in enumerate(edges):
        adj[v].append((w,i,s))
        adj[w].append((v,i,-s))
    q, d, counts = deque([origin]), {origin:0}, Counter({origin:1})
    while q:
        v = q.popleft()
        for w,_,_ in adj[v]:
            if w not in d:
                d[w] = d[v]+1
                q.append(w)
            if d[w]==d[v]+1:
                counts[w] += counts[v]
    return d,counts


def pack(edges):
    ids = defaultdict(list)
    for h,(v,w,s) in enumerate(edges):
        ids[v,w].append((h,s))
        ids[w,v].append((h,-s))
    used = set()
    for i,j in permutations(idx,2):
        a,b,c = sorted(set(idx)-{i,j}, reverse=i>j)
        order = [i,j,a,b,c]
        u = 31
        vertices = [u]
        for r,q in ((i,j),(a,b)):
            t = u ^ (1<<r) ^ (1<<q)
            vertices.extend([y(u,r), y(t,q), x(t)])
            u = t
        assert vertices[-1]==0
        path = []
        for v,w in zip(vertices,vertices[1:]):
            h,s = next((h,s) for h,s in ids[v,w] if h not in used)
            used.add(h)
            path.append([h,s])
        yield dict(order=order, vertices=vertices, path=path)


def lean_check(rec):
    """Bind the bit strings to the raw rows, including signs, in replay order."""
    import re
    src = Path(__file__).resolve().parents[1]/"lean"/"BeilinsonSoule"/"PencilTable.lean"
    bits = dict(re.findall(r"^def (\w+) : Nat := (0x[\da-f]+)$",
                           src.read_text(encoding="utf-8"),re.M))
    def check(key,n,entries):
        a = int(bits.pop(key),16)
        for x in entries:
            assert a%(1<<n)==x, key
            a >>= n
        assert a==0
    check("endpoint",16,(v+256*w if s==1 else w+256*v for v,w,s in rec["edges"]))
    steps = [e for p in rec["paths"] for e in p["path"]]
    check("walks",9,(k for k,s in steps))
    check("backwards",1,(int(s<0) for k,s in steps))
    owner = {k:j//6 for j,(k,s) in enumerate(steps)}
    check("owner",5,(owner.get(i,0) for i in range(450)))
    d = [rec["distance"].get(i,0) for i in range(192)]
    check("levelData",3,d)
    check("potentialData",6,(36+240*Q(rec["potential"][j]) for j in d))
    assert not bits


def network():
    raw, rec, mat = decode()
    edges = rec["edges"]
    d,counts = routes(edges,31)
    f,reverse = routes(edges,0)
    assert len(d)==len(f)==87 and d[0]==6 and counts[0]==reverse[31]==30720
    assert all(d[v]+f[v]==6 for v in d)
    paths = list(pack(edges))
    assert len(paths)==20
    assert len({i for w in paths for i,_ in w["path"]})==120
    target = [int(j=="L31")-int(j=="origin") for j in rec["columns"]]
    for w in paths:
        assert len(w["path"])==6 and [
            sum(c*mat[i][j] for i,c in w["path"]) for j in range(len(target))
        ]==target
    sizes = Counter()
    for v,w,_ in edges:
        if d[v]!=d[w]:
            sizes[min(d[v],d[w])] += 1
    levels = [sizes[k] for k in range(6)]
    assert levels==[20,20,80,120,60,80]
    voltage = [Q(0)]
    for k in levels:
        voltage.append(voltage[-1]-Q(1,k))
    flow = [s*(voltage[d[v]]-voltage[d[w]]) for v,w,s in edges]
    assert [sum(flow[i]*r[j] for i,r in enumerate(mat))
            for j in range(len(target))]==target
    assert sum(z*z for z in flow)==-voltage[-1]==Q(3,20)
    # Sharp rows are exactly the edges at the five top exits, in two stages.
    tight = {i for i,r in enumerate(flow) if abs(r)==Q(1,20)}
    stars = [y(31,i) for i in idx]
    assert len(tight)==40 and tight=={h for h,(v,w,_) in enumerate(edges)
                                     if v in stars or w in stars}
    cuts = []
    for bits in product([0,1],repeat=5):
        zone = {31}.union({v for v,a in zip(stars,bits) if a})
        crossing = [h for h,(v,w,_) in enumerate(edges) if (v in zone)!=(w in zone)]
        assert len(crossing)==20 and set(crossing)<=tight
        cuts.append(crossing)
    assert len(set(map(tuple,cuts)))==32
    # In the complement of tight edges everything except the top and the
    # five middle vertices is still connected to the base.
    dd,_ = routes([e for i,e in enumerate(edges) if i not in tight],0)
    assert set(dd)==set(d)-zone
    rec.update(distance=d, levels=levels, count=counts[0], paths=paths, cuts=cuts,
               potential=list(map(str,voltage)), decoder=list(map(str,flow)))
    lean_check(rec)
    return raw, rec


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--out",type=Path)
    opt = p.parse_args()
    _,r = network()
    if opt.out:
        with opt.out.open("xb") as f:
            f.write(json.dumps(r,sort_keys=True,separators=(",",":")).encode())
    print("450 signed rows, 87 vertices, 30720 shortest paths, 20 disjoint paths, 32 minimum cuts")
    print("widths",r["levels"],"optimal squared gain 3/20")
