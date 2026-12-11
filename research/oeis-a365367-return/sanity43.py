"""Finite enumeration only. Run with Python 3.9+; no external packages."""
from collections import Counter
from pathlib import Path
import json

limit, cap = 10**6, 500
residues = (19, 22, 37, 40)
p3 = [3**c for c in range(cap+1)]
p5 = [5**c for c in range(cap+1)]
hist, hits, by_class = Counter(), Counter(), Counter()
first = {}
misses = []
failures = {}
prefixes = pairs = 0
for n in range(1,limit+1):
    if n%81 not in residues:
        continue
    by_class[n%81] += 1
    u = [n]
    while u[-1]%3 and len(u)<=cap:
        u.append((5*u[-1]+1)//3)
    if u[-1]%3:
        misses.append(n)
        continue
    j = len(u)-1
    hist[j] += 1
    first.setdefault(j,n)
    prefixes += j
    pairs += j*(j+1)//2
    for i in range(j):
        k = j-i
        # x_i = u_j * 3^(k-1) / 5^k, k >= 1.
        den = p5[k]
        rem = (u[j]*p3[k-1]) % den
        if not 3*den <= 10*rem <= 7*den:
            failures.setdefault('interval',dict(n=n,i=i,j=j,rem=rem,den=den))
        dist = abs(2*rem-den)
        for c in range(1,k+1):
            # Once false, the strict premise stays false for all larger c.
            if 5*p5[c]*dist >= den:
                break
            hits[c] += 1
            if (2*u[i]-1)%p3[c] and (2*u[i]+1)%p3[c]:
                failures.setdefault('divisibility',dict(n=n,i=i,j=j,c=c,u_i=u[i]))
assert sum(by_class.values()) == sum((limit-r)//81+1 for r in residues)
top = max(hist)
report = dict(inclusive=[1,limit],residue_counts=dict(by_class),step_cap=cap,
              starts=sum(by_class.values()),unresolved=misses,maximum_observed_j=top,
              least_witness=first[top],distribution=dict(sorted(hist.items())),
              prefix_indices=prefixes,eligible_index_C_pairs=pairs,
              strict_premise_true_by_C=dict(sorted(hits.items())),
              strict_premise_true=sum(hits.values()),first_failures=failures)
Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
print(report)
raise SystemExit(int(bool(misses or failures)))
