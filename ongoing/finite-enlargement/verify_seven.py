"""Verify the seven-column certificates, independently of the search.

The arithmetic oracle is the contributed direct.py.  This file does not use
the sorting, cube, compression, basis or solution routines in that replay.
Run with standard Python 3.12 and no optimization.  See Seven-columns.md.
"""
from collections import Counter
from copy import deepcopy
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import sys

HERE = Path(__file__).resolve().parent
PACKET = HERE.parents[1] / "contributions" / "finite-enlargement"
sys.path.insert(0, str(PACKET))
import direct


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify_manifest():
    records = (PACKET / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    require(len(records) == 32, "unexpected manifest")
    for record in records:
        digest, name = record.split("  ", 1)
        file = (PACKET / name).resolve()
        require(file.is_relative_to(PACKET), "member outside archive")
        require(hashlib.sha256(file.read_bytes()).hexdigest() == digest, name)


class Projective:
    """A projectivity is identified by its ordered images of infinity, 0, 1."""

    def __init__(self, field, data):
        self.step, self.one = field()
        self.slots = tuple(data["slots"])
        self.A, self.R = data["A"], data["R"]
        self.old = data["old"]
        require(self.old + 1 == len(self.slots), "slots")

    @lru_cache(maxsize=180000)
    def advance(self, g, raw):
        return tuple(self.step(x, raw) for x in g)

    def act(self, g, slot):
        require(type(slot) is int and 0 < abs(slot) <= len(self.slots), "bad slot")
        raw = self.slots[abs(slot)-1]
        return self.advance(g, raw if slot > 0 else -raw)

    def fox(self, column, shift):
        """Return the integral right Fox column times the indicated translate."""
        x = self.one
        for i in shift:
            x = self.act(x, i)
        start = x
        out = Counter()
        for i in column:
            if i > 0:
                out[i, x] += 1
            x = self.act(x, i)
            if i < 0:
                out[-i, x] -= 1
        require(x == start, "relation does not fix a projective frame")
        return out

    def upper(self, cert):
        keep = cert["keep"]
        known = set(keep)
        require(len(known) == len(keep) == 7, "seed count")
        require(all(type(j) is int and 0 <= j < len(self.A) for j in known), "seed index")
        for w in self.R:
            require(all(abs(x) <= self.old for x in w), "new slot in old words")
            self.fox(w, [])
        for j in keep:
            self.fox(self.A[j], [])
        for j, terms in cert["steps"]:
            require(type(j) is int and 0 <= j < len(self.A) and j not in known, "target")
            delta = self.fox(self.A[j], [])
            for k, n, shift in terms:
                require(type(k) is int and (-len(self.R) <= k < 0 or k in known),
                        "undeclared prerequisite")
                require(type(n) is int and n != 0, "coefficient")
                word = self.R[-1-k] if k < 0 else self.A[k]
                for entry, value in self.fox(word, shift).items():
                    delta[entry] -= n * value
            require(not any(delta.values()), f"wrong signed Fox identity at square {j}")
            known.add(j)
        require(known == set(range(len(self.A))), "not all squares recovered")


def mod2_reduce(mask, echelon):
    """Normal representative in a quotient of a finite binary vector space."""
    for pivot in sorted(echelon, reverse=True):
        if (mask >> pivot) & 1:
            mask ^= echelon[pivot]
    return mask


def extend(echelon, row):
    while row:
        pivot = row.bit_length() - 1
        if pivot not in echelon:
            echelon[pivot] = row
            return
        row ^= echelon[pivot]


class Squares:
    """Recover raw square exchanges from exact projective actions on a frame."""

    def __init__(self, group, function_case):
        self.g = group
        if function_case:
            self.dirs = [tuple(a for a in range(1, 49)
                               if ((a % 7)**2 + (a // 7)**2) % 7 == n)
                         for n in range(1, 6)]
            require(tuple(map(len, self.dirs)) == (8,)*5, "function directions")
        else:
            self.dirs = []
            j = 1
            for n in (4, 8, 12, 20, 24):
                self.dirs.append(tuple(range(j, j+n)))
                j += n
        self.color = {a: i for i, directions in enumerate(self.dirs) for a in directions}
        action = group.advance
        one = group.one
        names = {action(one, a): a for a in self.color}
        require(len(names) == len(self.color), "repeated direction")
        inv = {a: names[action(one, -a)] for a in self.color}
        self.inv = inv
        require(all(inv[inv[a]] == a and inv[a] != a and
                    self.color[a] == self.color[inv[a]] for a in inv), "orientation")
        old = set(group.slots[:-1])
        require(old | {inv[a] for a in old} == set(sum(self.dirs[:4], ())), "old alphabet")
        require(group.slots[-1] == (9 if function_case else 45), "adjoined direction")
        self.table = {}
        reps = set()
        for i, j in combinations(range(5), 2):
            def values(first, second):
                result = {}
                for a, b in product(self.dirs[first], self.dirs[second]):
                    m = action(action(one, a), b)
                    require(m not in result, "factorization not unique")
                    result[m] = a, b
                return result
            ab, ba = values(i, j), values(j, i)
            require(ab.keys() == ba.keys(), "missing square")
            for m, (a, b) in ab.items():
                x, y = ba[m]
                boundary = (a, b, inv[y], inv[x])
                reverse = tuple(inv[t] for t in reversed(boundary))
                rotations = {w[r:]+w[:r] for r in range(4) for w in (boundary, reverse)}
                require(len(rotations) == 8, "degenerate square")
                rep = min(rotations)
                reps.add(rep)
                self.table[a, b] = x, y, rep
                self.table[x, y] = a, b, rep
        self.squares = sorted(reps)
        self.bit = {w: 1 << j for j, w in enumerate(self.squares)}
        for w in self.squares:
            for r in range(4):
                a, b, c, d = w[r:]+w[:r]
                require(self.table[a, b] == (inv[d], inv[c], w), "inconsistent rotation")

    def swaps(self, word, order):
        w = list(word)
        result = 0
        for j in order:
            x, y, rep = self.table[w[j], w[j+1]]
            result ^= self.bit[rep]
            w[j:j+2] = [x, y]
        return w, result

    def cube_rows(self):
        for i, j, k in combinations(range(5), 3):
            for word in product(self.dirs[k], self.dirs[j], self.dirs[i]):
                left, l = self.swaps(word, (0, 1, 0))
                right, r = self.swaps(word, (1, 0, 1))
                require(left == right, "cube fails to close")
                yield l ^ r

    def fill(self, word):
        slots, inv = self.g.slots, self.inv
        w = [slots[i-1] if i > 0 else inv[slots[-1-i]] for i in word]
        result = 0
        j = 0
        while j+1 < len(w):
            a, b = w[j:j+2]
            if self.inv[a] == b:
                del w[j:j+2]
            elif self.color[a] > self.color[b]:
                x, y, rep = self.table[a, b]
                result ^= self.bit[rep]
                w[j:j+2] = [x, y]
            else:
                j += 1
                continue
            j = max(0, j-1)
        require(not w, "word does not reduce to the identity")
        return result

    def lower(self, keep):
        echelon = {}
        count = 0
        for v in self.cube_rows():
            extend(echelon, v)
            count += 1
        c = len(echelon)
        for w in self.g.R:
            extend(echelon, self.fill(w))
        b = len(echelon)
        residues = [mod2_reduce(self.fill(w), echelon) for w in self.g.A]
        partial, all_rows = {}, {}
        for j in keep:
            extend(partial, residues[j])
        for r in residues:
            extend(all_rows, r)
        require(len(all_rows) == len(partial) == 7, "wrong mod-two image dimension")
        print("raw squares", len(self.squares), "marked cubes", count,
              "cube rank", c, "with old words", b, "with seven", b+len(partial))
        return residues

def check(label, folder, field):
    d = json.loads((folder/"square.json").read_bytes())
    proof = json.loads((HERE/(label+".json")).read_bytes())
    g = Projective(field, d)
    g.upper(proof)
    print(label, "old", len(g.R), "retained", proof["keep"],
          "independent Fox identities", len(proof["steps"]))
    squares = Squares(g, label == "functions")
    residues = squares.lower(proof["keep"])
    for remove in proof["keep"]:
        span = {}
        for j in proof["keep"]:
            if j != remove:
                extend(span, residues[j])
        require(len(span) == 6 and mod2_reduce(residues[remove], span), "redundant seed")
    damaged = deepcopy(proof)
    damaged["steps"][0][1][0][1] *= -1
    try:
        g.upper(damaged)
    except ValueError as err:
        require("wrong signed Fox identity" in str(err), "wrong negative control")
    else:
        raise ValueError("accepted wrong coefficient")
    print("PASS signed corruption rejected and all seven omissions detected")


if __name__ == "__main__":
    require(__debug__, "run without optimization")
    verify_manifest()
    check("functions", PACKET, direct.functions)
    check("gaussian", PACKET/"rational", direct.gaussian)
    print("PASS integral column generation, both inputs")
