"""Verify a sufficient subset of the positive terms using only sieve, gcd and integer arithmetic.

Run with no arguments to check the published witnesses. --find regenerates
them using screen.prime for search only, then checks them independently.
"""
import sys
from math import gcd, isqrt, prod
from pathlib import Path

root = Path(__file__).resolve().parent
lo, hi = 1001, 10000
limit = isqrt(hi**3)
flags = bytearray([1]) * (limit+1)
flags[0:2] = bytes(2)
for i in range(2, isqrt(limit)+1):
    if flags[i]:
        flags[i*i::i] = bytes((limit-i*i)//i+1)
primes = [i for i, bit in enumerate(flags) if bit]
small = [p for p in primes if p < hi]

def tree_product(xs):
    while len(xs) > 1:
        xs = [prod(xs[i:i+2]) for i in range(0, len(xs), 2)]
    return xs[0]

primorial = tree_product(primes)
def certified(x):
    assert 2 <= x < hi**3
    if x <= limit:
        return bool(flags[x])
    return gcd(x, primorial) == 1

# All odd powers with exponent at least three have base < n.
powers = []
for r in small:
    x = r**3
    while x < hi**3:
        powers.append((x, r))
        x *= r*r
powers.sort()

def threshold(n):
    bases = set()
    for x, r in powers:
        if x >= n**3:
            break
        if x % n == 1:
            bases.add(r)
    return n**3 * prod(bases)

def find(n, bound):
    from screen import prime
    value, ps = 1, []
    for p in small:
        if p >= n:
            break
        x = n*(n-p)**2 + 1
        if prime(x):
            value *= x
            ps.append(p)
            if value > bound:
                return ps
    raise ValueError(n)

if not __debug__:
    raise RuntimeError('Assertions must be enabled')
path = root/'witnesses.txt'
if sys.argv[1:] == ['--find']:
    rows = [' '.join(map(str, [n]+find(n, threshold(n)))) for n in range(lo, hi+1)]
    path.write_bytes(('\n'.join(rows)+'\n').encode())
rows = path.read_text().splitlines()
assert len(rows) == hi-lo+1
count = 0
for n, line in enumerate(rows, lo):
    key, *ps = map(int, line.split())
    assert key == n and len(set(ps)) == len(ps)
    assert all(2 <= p < n and flags[p] for p in ps)
    xs = [n*(n-p)**2+1 for p in ps]
    assert all(certified(x) for x in xs)
    assert prod(xs) > threshold(n)
    count += len(ps)
print(len(rows), 'inputs,', count, 'certified prime pairs, all strict product bounds passed')

