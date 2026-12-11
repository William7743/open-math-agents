"""Check the prefix counts with exact rational Machin intervals and small product spaces."""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import json


def bounds(q):
    # Twenty terms give a lower bound for atan(1/q) by alternating signs.
    lo = sum(Fraction((-1)**j, (2*j+1) * q**(2*j+1)) for j in range(20))
    return lo, lo + Fraction(1, 41*q**41)


def pairs(words):
    count = sum(v*v for v in Counter(words).values())
    assert count == sum(a == b for a in words for b in words)
    return count


lo5, hi5 = bounds(5)
lo239, hi239 = bounds(239)
lo = 16*lo5 - 4*hi239
hi = 16*hi5 - 4*lo239
scale = 10**20
assert int(lo*scale) == int(hi*scale) == 314159265358979323846
digits = str(int(lo*scale))[1:]
coarse = ''.join(str(int(d)//5) for d in digits)
rows = []
for width, expected in [(1, (48, 202)), (16, (5, 5))]:
    n = len(digits)-width+1
    full, half = (pairs([s[i:i+width] for i in range(n)]) for s in (digits, coarse))
    assert (full, half) == expected
    rows.append(dict(length=width, starts=n, exact=full, projected=half))

cases = 0
for q in range(1, 6):
    for t in range(6):
        for w in range(q):
            value = sum((q*u.count(w)-t)**2 for u in product(range(q), repeat=t))
            assert value == q**t * t * (q-1)
            cases += 1
result = dict(fractional_digits=digits, ordered_pairs=rows, second_moment_cases=cases)
Path(__file__).with_suffix('.json').write_text(json.dumps(result, indent=2)+'\n')
print(result)

