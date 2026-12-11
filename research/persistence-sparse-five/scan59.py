"""Check all 3^b 5^e 7^d with 0 <= b,d < L, 1 <= e <= L. Pure Python."""
from math import prod
from pathlib import Path
import json

A = 71735999337397515773773193359375
M = 1 << 32


def is_odd_word(n):
    return all(int(c) % 2 for c in str(n))


def scan(L):
    assert is_odd_word(A) and A == 5**32 * 3081037711
    P = [3**i for i in range(L)]
    Q = [7**i for i in range(L)]
    B = [5**i for i in range(L + 1)]
    small = []
    large = []
    screened = 0
    # Short numbers could have fewer digits than the modulus requires.
    for b, p in enumerate(P):
        if p >= 10**33:
            break
        for d, q in enumerate(Q):
            if p*q >= 10**33:
                break
            for e in range(1,L+1):
                m = p*q*B[e]
                if m >= 10**33:
                    break
                if is_odd_word(m):
                    small.append((b,e,d,m))
    # For e >= 32 solve 5^(e-32) * 3^b * 7^d = A/5^32 modulo 2^32.
    tails = {(3081037711*pow(5,32-e,M)) % M:e for e in range(32,L+1)}
    assert len(tails) == max(0,L-31)
    # For 1 <= e < 32 truncate the same 32-digit witness.
    tests = [(e,(1<<e)-1,(A % (10**e)) // B[e]) for e in range(1,min(L+1,32))]
    def visit(w,b,e,d):
        nonlocal screened
        if w*B[e] < 10**33:
            return
        screened += 1
        n = w*B[e]
        # A short suffix catches most candidates before decimal conversion.
        t = n % 1000000000000
        for _ in range(12):
            if not t & 1:
                return
            t //= 10
        if is_odd_word(n):
            large.append((b,e,d,n))
    for b, p in enumerate(P):
        for d, q in enumerate(Q):
            w = p*q
            low = w & (M-1)
            for e,mask,want in tests:
                if low & mask == want:
                    visit(w,b,e,d)
            if low in tails:
                visit(w,b,tails[low],d)
    both = []
    for b,e,d,m in small+large:
        n = prod(map(int,str(m)))
        if is_odd_word(n):
            both.append([m,n])
    return dict(L=L, triples=L**3, large_after_modular_filter=screened,
                short_odd=sorted(small), large_odd=sorted(large), adjacent_odd=sorted(both))


if __name__ == '__main__':
    test = scan(48)
    brute = sorted((b,e,d,3**b * 5**e * 7**d)
                   for b in range(48) for e in range(1,49) for d in range(48)
                   if is_odd_word(3**b * 5**e * 7**d))
    assert sorted(test['short_odd']+test['large_odd']) == brute
    ans = scan(1024)
    print(ans['triples'],ans['large_after_modular_filter'],len(ans['short_odd']),
          len(ans['large_odd']),len(ans['adjacent_odd']))
    Path(__file__).with_suffix('.json').write_text(json.dumps(ans,indent=2)+'\n')

