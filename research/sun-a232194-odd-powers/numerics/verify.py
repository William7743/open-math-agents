"""Recheck every recorded comparison and selected rows by trial division."""
import json
from fractions import Fraction
from pathlib import Path
from math import prod, isqrt

directory = Path(__file__).resolve().parent
summary = json.loads((directory / 'summary.json').read_text())
rows = [json.loads(line) for line in (directory / 'rows.jsonl').read_text().splitlines()]
assert [r['n'] for r in rows] == list(range(1001, 10001))
assert summary['checked'] == len(rows)
assert summary['failures'] == [r['n'] for r in rows if int(r['V']) <= int(r['T'])]
sizes = [len(r['R']) for r in rows]
assert (min(sizes), max(sizes)) == (summary['min_R_size'], summary['max_R_size'])
assert all(r['R'] == sorted(set(r['R'])) and int(r['T']) == r['n']**3 * prod(r['R']) for r in rows)
ratios = [Fraction(int(r['V']), int(r['T'])) for r in rows]
assert min(ratios) == Fraction(summary['minimum_ratio'])
assert rows[ratios.index(min(ratios))] == summary['minimum']


def trial(x):
    for d in range(2, isqrt(x) + 1):
        if x % d == 0:
            while x % d == 0:
                x //= d
            return d if x == 1 else None
    return x


for i in sorted({0, len(rows)-1, sizes.index(max(sizes)), ratios.index(min(ratios))}):
    row = rows[i]
    n = row['n']
    factors, rs = [], []
    for p in range(2, n):
        if trial(p) != p:
            continue
        base = trial(n*(n-p)**2+1)
        if base:
            factors.append(base)
        k = 3
        while p**k < n**3:
            if pow(p, k, n) == 1:
                rs.append(p)
                break
            k += 2
    assert (prod(factors), len(factors), rs) == (int(row['V']), row['factors'], row['R'])
    print('Trial division passed for n =', n)
print('All', len(rows), 'recorded comparisons and summary statistics checked.')
