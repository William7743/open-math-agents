"""Exact independent tests for the capped inequality. No floating point arithmetic."""
import json
from math import isqrt, gcd
from pathlib import Path
from collections import Counter

def test(A):
    k = len(A)
    t = isqrt(k**3)
    d = {x-y for x in A for y in A if x > y}
    assert len(set(A)) == k and len(d) == k*(k-1)//2
    bad = 2 * sum(t-i for i in range(1,t) if i not in d)
    counts = Counter(x+i for x in A for i in range(t))
    assert sum(v*v for v in counts.values()) + bad == k*t + t*t-t
    # The signed margin is a - b sqrt(k), with a,b nonnegative or a negative.
    a = bad-k*t
    b = 0
    for v in counts.values():
        a += k
        if v*v <= 4*k:
            a += v*v
            b += 2*v
    return dict(k=k, t=t, bad=bad, unconditional=bad>=k*t, capped=max(counts.values())**2>4*k,
        passes=a>=0 and a*a>=b*b*k, a=a,b=b,diameter=max(A)-min(A))

def rulers(p):
    # Ruzsa: i mod (p-1), g^i mod p. Use all cuts of several unit dilates.
    g = next(g for g in range(2,p) if len({pow(g,i,p) for i in range(p-1)})==p-1)
    m = p*(p-1)
    R = [i + (p-1)*((i-pow(g,i,p))%p) for i in range(p-1)]
    seen = set()
    for u in range(1,20):
        if gcd(u,m)!=1:continue
        for x in R:
            A = tuple(sorted(((y-x)*u)%m for y in R))
            if A not in seen:
                seen.add(A)
                yield A

def main():
    records = {}
    for p in [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71]:
        cases = [(A, test(A)) for A in rulers(p)]
        samples = [s for A,s in cases]
        records[p] = dict(tested=len(samples), failed=sum(not z['passes'] for z in samples),
            many=sum(z['unconditional'] for z in samples), spikes=sum(z['capped'] for z in samples),
            shortest=min(samples,key=lambda z:z['diameter']),
            failures=[dict(points=A,**s) for A,s in cases if not s['passes']])
    controls = [test([0,1,4,6]),test([0,1,4,9,11]),test([0,2,7,8,11,25]),test([0,10,40,60])]
    assert not controls[0]['passes'] and controls[-1]['unconditional']
    witness, = records[41]['failures']
    A = witness['points']
    assert len(A)==40 and A[0]==0 and A[-1]==1318
    assert len(set(x%41 for x in A))==40 and all((x+36)%41==36*pow(6,x,41)%41 for x in A)
    result = dict(ruzsa=records, controls=controls)
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print({k:sum(s[k] for s in records.values()) for k in ['tested','failed','many','spikes']})
    print([(p,z['failed']) for p,z in records.items() if z['failed']])
    print(controls)
if __name__ == '__main__':main()
