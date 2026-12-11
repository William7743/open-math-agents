"""Finite numerical screen only. Run with Python 3.10+ and no dependencies."""
from math import isqrt, prod
from fractions import Fraction
from pathlib import Path
import json

LOW, HIGH = 1001, 10000
LIMIT = HIGH**3


def sieve(m):
    flags = bytearray([1]) * (m + 1)
    flags[:2] = b'\0\0'
    for p in range(2, isqrt(m) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((m - p*p)//p + 1)
    return [p for p, flag in enumerate(flags) if flag]


def prime(x):
    # Deterministic Miller-Rabin for x < 2,152,302,898,747
    # using bases 2, 3, 5, 7, 11 (Jaeschke's strong pseudoprime bound).
    assert 2 <= x < 2152302898747
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43):
        if x % p == 0:
            return x == p
    d = x - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in (2, 3, 5, 7, 11):
        y = pow(a, d, x)
        if y == 1 or y == x - 1:
            continue
        for _ in range(s - 1):
            y = y*y % x
            if y == x - 1:
                break
        else:
            return False
    return True


def powers():
    # Every nontrivial prime power has base <= sqrt(LIMIT).
    bases, odd = {}, []
    for p in sieve(isqrt(LIMIT)):
        x, k = p*p, 2
        while x < LIMIT:
            bases[x] = p
            if k % 2:
                odd.append((x, p))
            x, k = x*p, k+1
    return bases, sorted(odd)


def evaluate(n, primes, bases, odd):
    v, count = 1, 0
    for p in primes:
        if p >= n:
            break
        q = n - p
        x = n*q*q + 1
        base = bases.get(x)
        if base is not None or prime(x):
            v *= base or x
            count += 1
    cube = n**3
    rs = set()
    for x, r in odd:
        if x >= cube:
            break
        if (x - 1) % n == 0:
            rs.add(r)
    return v, cube * prod(rs), sorted(rs), count


def main():
    primes = sieve(HIGH)
    bases, odd = powers()
    best = None
    failures = []
    sizes = []
    directory = Path(__file__).resolve().parent
    with (directory / 'rows.jsonl').open('w', encoding='utf-8') as output:
        for n in range(LOW, HIGH + 1):
            v, t, rs, count = evaluate(n, primes, bases, odd)
            row = dict(n=n, V=str(v), T=str(t), R=rs, factors=count)
            print(json.dumps(row), file=output)
            sizes.append(len(rs))
            if best is None or v * bt < bv * t:
                best, bv, bt = row, v, t
            if v <= t:
                if not failures:
                    print('First failure', row, flush=True)
                failures.append(n)
    summary = dict(first=LOW, last=HIGH, checked=len(sizes), failures=failures,
                   min_R_size=min(sizes), max_R_size=max(sizes),
                   minimum=best, minimum_ratio=str(Fraction(bv, bt)))
    result = json.dumps(summary, indent=2)
    (directory / 'summary.json').write_text(result + '\n', encoding='utf-8')
    print(result)


if __name__ == '__main__':
    main()
