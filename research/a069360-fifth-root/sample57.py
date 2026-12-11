"""Finite consistency test for H2. Python 3 and NumPy. No primality oracle."""
from math import isqrt
from pathlib import Path
import json

import numpy as np


def sieve(limit):
    p = np.ones(limit + 1, dtype=np.bool_)
    p[:2] = False
    for i in range(2, isqrt(limit) + 1):
        if p[i]:
            p[i * i::i] = False
    return p


def sample(limit=400000):
    primes = sieve(limit)
    r = np.arange(limit + 1)
    ok = primes & np.isin(r % 8, (5, 7)) & np.isin(r % 9, (2, 4, 5, 7))
    bases = [b for b in range(5, isqrt(limit) + 1) if primes[b] and b**5 <= limit]
    tests = []
    for x in range(8004, limit + 1, 8):
        if x > 60000 and x % 800 != 4:
            continue
        lo, hi = x // 6 + 1, x // 2
        count = int(
            np.count_nonzero(ok[lo:hi+1] & ok[x-hi:x-lo+1][::-1]))
        bound = sum(b**5 <= x for b in bases)
        assert count > bound
        tests.append((x, count, bound))
    least = min(tests, key=lambda t: t[1] - t[2])
    return dict(columns=["X", "restricted_prime_pairs", "possible_prime_bases"],
                total=len(tests), minimum_margin=least[1]-least[2], first_minimum=least, tests=tests)


if __name__ == "__main__":
    result = sample()
    Path(__file__).with_suffix(".json").write_text(json.dumps(result) + "\n", encoding="utf8")
    print({k: v for k, v in result.items() if k != "tests"})

