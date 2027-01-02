"""Independent frame and sign check. Only the finite field arithmetic is shared."""
import argparse
import json
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path

from field import Field


class Frames:
    def __init__(self, field):
        self.F = field
        self.memo = {}

    def sign(self, t):
        seen = set()
        cycles = 0
        for i in range(len(t)):
            if i not in seen:
                cycles += 1
                while i not in seen:
                    seen.add(i)
                    i = t[i]
        return (-1)**(len(t) - cycles)

    def normalize(self, t):
        # Translate the pole to infinity first. Interpolate the remaining affine frame.
        f = self.F
        pole, *tail = t
        if pole != -1:
            tail = [0 if x == -1 else f.inv(f.sub(x, pole)) for x in tail]
        b, c, *rest = tail
        scale = f.inv(f.sub(c, b))
        return tuple(f.mul(scale, f.sub(x, b)) for x in rest)

    def orbit(self, t):
        key = self.normalize(t)
        if key not in self.memo:
            images = []
            for abc in permutations(range(len(t)), 3):
                indices = abc + tuple(i for i in range(len(t)) if i not in abc)
                values = self.normalize(tuple(t[i] for i in indices))
                images.append((values, self.sign(indices)))
                if len(values) == 2:
                    images.append((values[::-1], -self.sign(indices)))
            first = min(images)[0]
            orient = sum({s for k, s in images if k == first})
            for k, s in images:
                self.memo[k] = (first, s*orient)
        return self.memo[key]

    def delete(self, t):
        return [(1 if i % 2 == 0 else -1, t[:i]+t[i+1:]) for i in range(len(t))]

    def collect(self, chain):
        out = {}
        for c, t in chain:
            key, s = self.orbit(t)
            out[key] = out.get(key, 0) + c*s
        return {k: a for k, a in out.items() if a}

    def all_columns(self, size):
        # Three ordered points may always be moved to the fixed frame.
        for tail in combinations(range(2, self.F.q), size-3):
            yield self.collect(self.delete((-1, 0, 1, *tail)))


def require(ok, message):
    if not ok:
        raise ValueError(message)


def verify(certificate):
    base = Field(**certificate["base"])
    ext = Field(**certificate["extension"])
    embed = ext.embed(base, certificate["root"])
    frame = Frames(ext)

    def points(t, n, f):
        require(len(t) == len(set(t)) == n, "repeated point or wrong tuple size")
        require(all(type(x) is int and (x == -1 or f.valid(x)) for x in t), "bad point")
        return tuple(t)

    terms = []
    for c, t in certificate["cycle"]:
        require(type(c) is int and abs(c) == 1, "input signs must be ±1")
        terms.append((c, tuple(map(embed, points(t, 5, base)))))
    require(not frame.collect((s*c, u) for c, t in terms for s, u in frame.delete(t)),
            "not a cycle")
    for c, t in certificate["filling"]:
        require(type(c) is str and Fraction(c), "expected a nonzero rational string")
        for s, face in frame.delete(points(t, 6, ext)):
            terms.append((-Fraction(c)*s, face))
    actual = [[list(k), s] for k, s in (frame.orbit(t) for _, t in terms)]
    require(actual == certificate["partition"], "wrong signed orbit partition")
    require(not frame.collect(terms), "nonzero full residual")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("files", nargs="+", type=Path, help="one or more JSON or JSONL certificate files")
    for name in cli.parse_args().files:
        raw = name.read_text(encoding="utf-8-sig")
        if not raw.strip():
            cli.error(f"empty certificate file: {name}")
        for text in raw.splitlines() if name.suffix == ".jsonl" else [raw]:
            data = json.loads(text)
            verify(data)
            print(data.get("case", name), "verified", len(data["cycle"]), "signed pentads,",
                  len(data["filling"]), "terms")
