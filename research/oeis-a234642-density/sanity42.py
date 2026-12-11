"""Run with Python 3.9+. All comparisons use exact integers."""
import json
from math import isqrt
from pathlib import Path

lo, hi = 4001, 2_000_000
prime = bytearray([1]) * (hi + 1)
prime[:2] = bytes(2)
for p in range(2, isqrt(hi) + 1):
    if prime[p]:
        prime[p*p::p] = bytes((hi - p*p)//p + 1)

counts = [0]*6
peaks = {}
samples = {}
tested = {}
def test(name, x, lhs, rhs):
    tested[name] = tested.get(name, 0) + 1
    if lhs > rhs:
        raise SystemExit(f'counterexample {name} {x=} {lhs=} {rhs=} {counts=}')
    old = peaks.get(name)
    gap = 1 if old is None else lhs*old['rhs'] - rhs*old['lhs']
    if gap > 0:
        peaks[name] = dict(first=x, last=x, ties=1, lhs=lhs, rhs=rhs,
                           P1=counts[1], P5=counts[5])
    elif gap == 0:
        old['last'] = x
        old['ties'] += 1

for x in range(2, hi + 1):
    if prime[x]:
        counts[x % 6] += 1
    if x < lo - 1:
        continue
    u, v = counts[1], counts[5]
    a, b = 3*max(u, v), 4*min(u, v)
    if x >= lo:
        test('balance', x, a, b)
    row = dict(P1=u, P5=v, balance=[a,b], in_domain=x>=lo)
    if x % 2 == 0:
        r, s = {0:(1,5), 2:(1,1), 4:(5,5)}[x % 6]
        C = (x-r)//6 + 1
        lhs, rhs = (u+v)**2*C, (x+1)*counts[r]*counts[s]
        if x >= lo:
            test('even', x, lhs, rhs)
            test('even_mod6_'+str(x%6), x, lhs, rhs)
        row.update(r=r,s=s,C=C,even=[lhs,rhs])
    if x in (4000,4001,4002,4003,4004,4006,10000,100000,1000000,hi):
        samples[x] = row

assert tested['balance'] == hi-lo+1 and tested['even'] == hi//2-(lo-1)//2
for x, row in samples.items():
    if x <= 4006:
        for r in (1,5):
            assert row['P'+str(r)] == sum(n>=2 and all(n%d for d in range(2,isqrt(n)+1))
                                          for n in range(r,x+1,6))
        if 'C' in row:
            assert row['C'] == sum(n%6==row['r'] for n in range(x+1))
report = dict(inclusive=[lo,hi], tested=tested, prime_count=sum(counts),
              metric='maximum lhs/rhs; first and last x attaining maximum, number of ties',
              peaks=peaks, samples=samples, failures=0)
Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(tested, peaks, samples[4001], samples[4002], sum(counts))
