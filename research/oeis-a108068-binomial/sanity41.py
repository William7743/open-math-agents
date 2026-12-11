"""Exact finite checks. Run with Python 3.10+; only small witnesses are printed."""
from itertools import combinations
from math import comb, factorial, prod
from collections import Counter
from pathlib import Path
import json

N = 500
f = [factorial(i) for i in range(N + 1)]
groups = {}
for a in range(1, N + 1):
    for b in range(a, N + 1):
        groups.setdefault(f[a] * f[b], []).append((a, b))

hist = Counter(map(len, groups.values()))
collisions = [g for g in groups.values() if len(g) > 1]
pair_count = triple_count = 0
maxima = dict(h=0, k=0, r=0)
failures = {}
def check(ok, name, witness):
    if not ok and (name not in failures or witness < failures[name]):
        failures[name] = witness

def step(p, q):
    a, b = p
    c, d = q
    k = b - d
    return c - a - k, k

for g in collisions:
    for p, q in combinations(g, 2):
        pair_count += 1
        a, b = p
        c, d = q
        h = c - a
        r, k = step(p, q)
        for name, value in zip(maxima, (h, k, r)):
            maxima[name] = max(maxima[name], value)
        check(a < c and b > d and h > k > 0, 'order', [p, q])
        delta = c.bit_count() + d.bit_count() - a.bit_count() - b.bit_count()
        check(r == delta, 'binary_digit_sum', [p, q])
        check(k >= 0 and comb(c, h) * prod(range(k + 1, k + r + 1)) == comb(b, k),
              'binomial', [p, q])
    for p, q, t in combinations(g, 3):
        triple_count += 1
        r1, k1 = step(p, q)
        r2, k2 = step(q, t)
        check(r1 * k2 > r2 * k1, 'strict_slope', [p, q, t])

# 7! exceeds 720, so both coordinates of every ordered solution are <= 6.
ordered = [(i, j) for i in range(7) for j in range(7) if f[i] * f[j] == 720]
check(len(ordered) == 6 and f[7] > 720, 'ordered_720', ordered)
report = dict(domain='1 <= a <= b <= 500', inputs=sum(n*m for n,m in hist.items()),
              distinct_products=len(groups), multiplicity_histogram=dict(sorted(hist.items())),
              collision_groups=len(collisions), maximum_size=max(hist),
              maximum_group_examples=[g for g in collisions if len(g)==max(hist)][:3],
              collision_examples=collisions[:4], last_collision=collisions[-1],
              pairs_per_check=pair_count, all_triples=triple_count, step_maxima=maxima,
              digit_sum_delta='popcount(c)+popcount(d)-popcount(a)-popcount(b)',
              ordered_720_domain='0..6 squared, since 7! > 720',
              ordered_720=ordered, ordered_720_count=len(ordered), failures=failures)
s = json.dumps(report, indent=2)
Path(__file__).with_suffix('.json').write_text(s + '\n', encoding='utf-8')
print(json.dumps(report))
raise SystemExit(int(bool(failures)))
