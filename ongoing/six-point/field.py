"""Small finite fields, packed in the polynomial basis, low digit first."""

from functools import lru_cache
from math import isqrt


class Field:
    def __init__(self, p, modulus=(0, 1)):
        if type(p) is not int or p < 2 or any(p % i == 0 for i in range(2, isqrt(p) + 1)):
            raise ValueError("expected a prime")
        if (len(modulus) < 2 or modulus[-1] != 1
                or any(type(c) is not int or not 0 <= c < p for c in modulus)):
            raise ValueError("expected a monic polynomial over the prime field")
        self.p = p
        self.f = tuple(modulus)
        self.d = len(modulus) - 1
        self.q = p ** self.d
        self.neg = lru_cache(maxsize=4096)(self._neg)
        self.inv = lru_cache(maxsize=4096)(self._inv)
        if self.d > 1:
            self.mul = lru_cache(maxsize=65536)(self.mul)
            self.add = lru_cache(maxsize=65536)(self.add)
            # Every proper factorization has a monic divisor of degree <= d/2.
            for k in range(1, self.d // 2 + 1):
                for i in range(p**k):
                    g = self.digits(i, k) + [1]
                    h = list(self.f)
                    for j in reversed(range(self.d - k + 1)):
                        a = h[j+k]
                        for u, b in enumerate(g):
                            h[j+u] = (h[j+u] - a*b) % p
                    if not any(h):
                        raise ValueError("reducible modulus")

    def digits(self, a, n):
        out = []
        for _ in range(n):
            a, b = divmod(a, self.p)
            out.append(b)
        return out

    def valid(self, a):
        return type(a) is int and 0 <= a < self.q

    def add(self, a, b):
        if self.d == 1:
            return (a+b) % self.p
        return sum(((x+y) % self.p) * self.p**i for i, (x, y) in
                   enumerate(zip(self.digits(a, self.d), self.digits(b, self.d))))

    def _neg(self, a):
        return sum((-x % self.p) * self.p**i for i, x in enumerate(self.digits(a, self.d)))

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def mul(self, a, b):
        p = self.p
        if self.d == 1:
            return a*b % p
        c = 0
        for x in self.digits(b, self.d):
            c = self.add(c, sum((x*y % p)*p**i for i, y in enumerate(self.digits(a, self.d))))
            high, a = divmod(a*p, self.q)
            a = self.sub(a, sum((high*y % p)*p**i for i, y in enumerate(self.f[:-1])))
        return c

    def _inv(self, a):
        if not a:
            raise ZeroDivisionError
        r = 1
        k = self.q - 2
        while k:
            if k % 2:
                r = self.mul(r, a)
            k //= 2
            a = self.mul(a, a)
        return r

    def embed(self, base, root):
        if base.p != self.p or not self.valid(root):
            raise ValueError("invalid embedding data")

        def evaluate(coeffs):
            r = 0
            for x in reversed(coeffs):
                r = self.add(self.mul(r, root), x)
            return r

        if evaluate(base.f):
            raise ValueError("generator image is not a root")
        return lambda x: -1 if x == -1 else evaluate(base.digits(x, base.d))
