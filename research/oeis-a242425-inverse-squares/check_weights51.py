"""Exact integer-product check of the candidate Chebyshev inequality for A242425.

Run with Python 3.9 or later. Uses no floating-point approximations.
"""
from pathlib import Path
from math import prod, isqrt
import json

BOUND = 100_000
sieve = bytearray([1]) * (BOUND + 1)
sieve[:2] = bytes(2)
for n in range(2, isqrt(BOUND) + 1):
    if sieve[n]:
        sieve[n*n::n] = bytes((BOUND - n*n)//n + 1)
primes = [q for q in range(2, BOUND + 1) if sieve[q]]
powers = {}
for q in primes:
    u, e = q, 1
    while u <= BOUND:
        assert u not in powers
        powers[u] = (q, e)
        u, e = u*q, e+1

small = [(u, q) for u, (q, e) in powers.items() if u**3 <= BOUND]
def chebyshev_product(p, j):
    """exp(psi((p-1)^(1/j))) as an integer."""
    return prod(q for u, q in small if u**j < p)

exceptions, tight, endpoints = [], [], []
tested, prime_hits, composite_hits = 0, 0, 0
for p in primes:
    if p <= 400:
        continue
    tested += 1
    residues = {}
    for k in range(1, isqrt(p-1)+1):
        u = pow(k*k, -1, p)
        assert k*k*u % p == 1 and u not in residues
        residues[u] = k
    hits = [(k, u, *powers[u]) for u, k in residues.items() if 1 < u < p-1 and u in powers]
    if p-1 in powers and p-1 in residues:
        endpoints.append([p, residues[p-1], p-1, *powers[p-1]])
    assert all(e % 2 for k, u, q, e in hits)
    assert any(e == 1 for k, u, q, e in hits)
    prime_hits += sum(e == 1 for k, u, q, e in hits)
    composite_hits += sum(e > 1 for k, u, q, e in hits)
    total = prod(q for k, u, q, e in hits)
    cap = chebyshev_product(p, 3) * chebyshev_product(p, 5)
    tail = prod(q for k, u, q, e in hits if e > 1)
    assert tail <= cap
    if total <= cap:
        exceptions.append([p, total, cap, hits])
    if total <= cap*10:
        tight.append([p, total, cap])

result = dict(domain=[401, BOUND], primes=tested, prime_hits=prime_hits,
              composite_hits=composite_hits, excluded_prime_power_endpoints=endpoints,
              exception_format='p, total product, upper product, list of (k, inverse, base, exponent)',
              exceptions=exceptions, within_factor_ten=tight)
Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
print(tested, prime_hits, composite_hits, endpoints, [x[0] for x in exceptions])

