"""A stress test for independent homomorphisms, with the primitive equation.

No general linear group, exterior-square representation or Adams operator
is used in this example. See the accompanying manuscript for the scope.
"""
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import permutations, product
from math import factorial


def require(ok, message):
    if not ok:
        raise ValueError(message)


def add(x, y):
    return tuple(i+j for i, j in zip(x, y, strict=True))


def scale(a, x):
    return tuple(a*i for i in x)


def act(e, x):
    return tuple(i*j for i, j in zip(e, x, strict=True))


# An element is (translation, sign-vector, swap). The linear part first
# interchanges the blocks if requested and then applies the signs.
def swap(x, p):
    n = len(x)//2
    return x[n:]+x[:n] if p else x


@lru_cache(maxsize=16384)
def mul(g, h):
    x, e, p = g
    y, f, q = h
    return add(x, act(e, swap(y, p))), act(e, swap(f, p)), p ^ q


def inv(g):
    x, e, p = g
    return swap(scale(-1, act(e, x)), p), swap(e, p), p


def tr(x):
    return x, (1,)*len(x), 0


def opposite(g):
    return scale(-1, g[0]), g[1], g[2]


def sign(order):
    return (-1)**sum(x > y for i, x in enumerate(order) for y in order[i+1:])


def put(chain, word, coefficient):
    chain[word] += coefficient
    if not chain[word]:
        del chain[word]


def torus(steps):
    return {tuple(steps[i] for i in order): sign(order)
            for order in permutations(range(len(steps)))}


def split(chain, steps, i, u, v, coefficient):
    """Boundary gives coefficient times P(u) + P(v) - P(u+v) in slot i."""
    items = steps[:i] + (u, v) + steps[i+1:]
    for order in permutations(range(len(items))):
        if order.index(i) < order.index(i+1):
            put(chain, tuple(items[j] for j in order), coefficient*(-1)**i*sign(order))


def prism(chain, steps, g, coefficient):
    """In successive increments the conjugating element is inserted once."""
    for word, c in torus(steps).items():
        second = tuple(mul(mul(g, x), inv(g)) for x in word)
        for i in range(len(word)+1):
            put(chain, word[:i]+(g,)+second[i:], (-1)**i*c*coefficient)


def faces(word):
    # Right coinvariants. Consecutive increments u,v coalesce to vu.
    yield word[1:], 1
    for i in range(1, len(word)):
        yield word[:i-1]+(mul(word[i], word[i-1]),)+word[i+1:], (-1)**i
    yield word[:-1], (-1)**len(word)


def vertices(word):
    v = tr((0,)*len(word[0][0]))
    out = [v]
    for g in word:
        v = mul(g, v)
        out.append(v)
    return out


def examples(d, c):
    require(d >= 2 and c >= 2, "use d,c >= 2")
    zero, ones = (0,)*d, (1,)*d
    units = tuple(tuple(int(i == j) for j in range(d)) for i in range(d))
    left = tuple(tr(x+zero) for x in units)
    right = tuple(tr(zero+x) for x in units)
    both = tuple(tr(x+x) for x in units)
    z = {word: 2*n for word, n in torus(tuple(map(tr, units))).items()}
    a, b = Counter(), Counter()
    # Split the d diagonal slots, from left to right.
    for i in range(d):
        for choices in product((left, right), repeat=i):
            steps = tuple(t[j] for j, t in enumerate(choices)) + both[i:]
            split(a, steps, i, left[i], right[i], -2)
    for choices in product((0, 1), repeat=d):
        if 0 not in choices or 1 not in choices:
            continue
        i, j = choices.index(0), choices.index(1)
        steps = tuple((left, right)[t][k] for k, t in enumerate(choices))
        signs = tuple(-1 if k in (i, j) else 1 for k in range(d)) + ones
        u = left[i]
        # S(u,u) + S(-u,2u) avoids all zero or repeating steps.
        split(a, steps, i, u, u, 1)
        split(a, steps, i, opposite(u), mul(u, u), 1)
        prism(a, steps, (zero+zero, signs, 0), -1)
    for k in range(1, c):
        split(b, left, 0, tr(scale(k, left[0][0])), left[0], -2)
    multiples = (tr(scale(c, left[0][0])),) + left[1:]
    prism(b, multiples, (zero+zero, ones+ones, 1), 2)
    return z, a, b


def images(word, c):
    zero = (0,)*len(word)
    x = [step[0] for step in word]
    yield 1, tuple(tr(v+v) for v in x), 1
    yield 1, tuple(tr(v+zero) for v in x), -1
    yield 1, tuple(tr(zero+v) for v in x), -1
    yield 2, tuple(tr(zero+(c*v[0],)+v[1:]) for v in x), 1
    yield 2, tuple(tr(v+zero) for v in x), -c


def det(rows):
    if not rows:
        return 1
    return sum((-1)**i * coeff * det([r[:i]+r[i+1:] for r in rows[1:]])
               for i, coeff in enumerate(rows[0]) if coeff)


def volume(word, d):
    coords = [inv(v)[0] for v in vertices(word)]
    diffs = [add(v, scale(-1, coords[0])) for v in coords[1:]]
    return sum(det([v[i:i+d] for v in diffs]) for i in range(0, len(coords[0]), d))


def assemble(chains, c):
    """The three row blocks have disjoint tags, including all newly introduced rows."""
    rows = defaultdict(Counter)
    weights = []
    for t, chain in enumerate(chains):
        for word, value in chain.items():
            j = len(weights)
            weights.append(value)
            for face, coeff in faces(word):
                rows[t, face][j] += (1 if t == 0 else -1)*coeff
            if t == 0:
                for block, item, coeff in images(word, c):
                    rows[block, item][j] += coeff
    matrix = []
    counts = Counter()
    for (t, _), row in rows.items():
        nz = {j: v for j, v in row.items() if v}
        if nz:
            matrix.append(nz)
            counts[t] += 1
    return matrix, weights, tuple(counts[i] for i in range(3))


def contract(rows, weights, collect=None):
    """Contract proportional columns of the solution using two-slot rows.

    The unknown at j is weight[j] times a new scalar. In these coordinates
    every row sums to zero. A row with two nonzero entries forces equality.
    """
    labs = list(range(len(weights)))
    stages = []
    while True:
        reduced, links = [], []
        for idx, row in enumerate(rows):
            x = Counter()
            for j, v in row.items():
                x[labs[j]] += v*weights[j]
            x = {k:v for k,v in x.items() if v}
            require(sum(x.values()) == 0, "relation missed")
            if len(x) == 2:
                links.append((idx, *x))
            if x:
                reduced.append(x)
        stages.append((len(set(labs)),len(reduced),len(links)))
        if not links:
            return labs, reduced, stages
        parent = {j:j for j in set(labs)}
        def root(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]
                i = parent[i]
            return i
        if collect is not None:
            collect["systems"].append(reduced)
        for idx, i, j in links:
            a, b = root(i), root(j)
            if a != b:
                if collect is not None:
                    collect["minor"].append((idx, max(a, b)))
                parent[max(a, b)] = min(a, b)
        labs = [root(j) for j in labs]


def locations(h, d, side, c):
    x, e, p = h
    l, r = (x[:d], e[:d], 0), (x[d:], e[d:], 0)
    if side == "diagonal":
        return mul(inv(l), r)
    if side == "first":
        return r
    if side == "second":
        return l
    if side == "J":
        return r, p
    if side == "L":
        return l, p, (e[d]*x[d]) % c
    raise ValueError(side)


def vector_rank(vectors):
    basis = {}
    for row in sorted(vectors):
        v = list(row)
        for k, a in enumerate(v):
            if a:
                if k not in basis:
                    basis[k] = v
                    break
                b = basis[k]
                v[:] = [b[k]*x-a*y for x, y in zip(v, b, strict=True)]
    return len(basis)


def translations(gens):
    """Rank of the translations in a subgroup of a signed permutation group."""
    if not gens:
        return 0
    g, *_ = gens
    e = tr((0,)*len(g[0]))
    reps = {e[1:]: e}
    todo = deque([e])
    vectors = set()
    while todo:
        g = todo.popleft()
        for h in gens:
            k = mul(g, h)
            part = k[1:]
            if part not in reps:
                reps[part] = k
                todo.append(k)
            diff = mul(k, inv(reps[part]))
            require(diff[1:] == e[1:], "Schreier translation")
            vectors.add(diff[0])
    return vector_rank(vectors)


def transport(chain, d, side, c):
    # All words here have d+2 distinct vertices. There is at most one
    # right coset containing d vertices because d >= 3.
    graph, count = defaultdict(list), 0

    def loc(h):
        return locations(h, d, side, c)

    for w in chain:
        views = defaultdict(list)
        for x in vertices(w):
            views[loc(x)].append(x)
        for label, base in views.items():
            if len(base) != d:
                continue
            a, b = [v for k, vs in views.items() if k != label for v in vs]

            def end(h):
                names = {loc(mul(v, inv(h))) for v in base}
                require(len(names) == 1, "ill-defined end")
                return names.pop()

            u, v, g = end(a), end(b), mul(a, inv(b))
            graph[u].append((v, g))
            graph[v].append((u, inv(g)))
            count += 1
    e = tr((0,)*(2*d))
    paths, components = {}, []
    for r in graph:
        if r in paths:
            continue
        paths[r] = e
        queue = deque([r])
        gens = set()
        while queue:
            u = queue.popleft()
            for v, g in graph[u]:
                w = mul(paths[u], g)
                if v not in paths:
                    paths[v] = w
                    queue.append(v)
                loop = mul(w, inv(paths[v]))
                # In each primitive direction project back to G.
                if side in ("first", "diagonal"):
                    loop = (loop[0][:d], loop[1][:d], 0)
                elif side == "second":
                    loop = (loop[0][d:], loop[1][d:], 0)
                gens.add(loop)
        components.append(translations(gens))
    require(max(components, default=0) == d, (side, components))
    return count, len(graph), len(components), components.count(d)


def main_case(d, c):
    chains = examples(d, c)
    z, a, b = chains
    for t, chain in enumerate(chains):
        for word in chain:
            require(len(word) == d + int(t > 0), "degree")
            vs = vertices(word)
            require(len(set(vs)) == len(vs), "repeated vertex")
            for x, e, p in vs:
                require(t == 2 or not p, "swap outside H")
                for i in range(0, len(x), d):
                    require(e[i:i+d].count(-1) % 2 == 0, "odd number of signs")
    mass = sum(n*volume(word, d) for word, n in z.items())
    require(mass == (-1)**d * 2 * factorial(d), "volume")
    for word in b:
        require(sum(coeff*volume(face, d) for face, coeff in faces(word)) == 0, "cocycle")
    rows, weights, counts = assemble(chains, c)
    require(all(sum(v*weights[j] for j, v in row.items()) == 0 for row in rows), "boundary")
    for j in (0, len(z), len(z)+len(a)):
        require(any(row.get(j) for row in rows), "deleted term was invisible")
    labels, reduced, stages = contract(rows, weights)
    require(not reduced and len(set(labels)) == 1, "not a circuit")
    sizes = tuple(map(len, chains))
    print("d,c", (d, c), "support", sizes, "rows", counts, "volume", mass, "contraction", stages)
    if d >= 3:
        for i, t in enumerate(("diagonal", "first", "second", "J", "L")):
            print(t, "edges, vertices, components, full rank", transport(a if i < 3 else b, d, t, c))
    return chains, rows, weights


if __name__ == "__main__":
    for parameters in [(3, 2), (4, 2), (4, 3), (4, 5)]:
        main_case(*parameters)
