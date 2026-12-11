"""Independently check the supplied finite covers, with no search or Lean dependency."""
from pathlib import Path
from math import isqrt, lcm
import json


def power(x, e, p):
    value = 1
    while e:
        if e & 1:
            value = value * x % p
        x = x * x % p
        e //= 2
    return value


def check_pair(p, r):
    assert p >= 3 and all(p % d for d in range(2, isqrt(p) + 1))
    assert 2 <= r < p - 1
    half = 0
    total = 0
    for b in range(1, p):
        w = power(b, r - 1, p)
        v = w * b % p
        if 2*b < p:
            half += w
        assert total % p != v
        total += v
    assert half % p


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    records = json.loads(Path(__file__).with_name('periods37.json').read_bytes())
    todo = [i for i in range(7, 101) if lcm(120, *range(1, i)) % i]
    assert [rec['n'] for rec in records] == todo
    used = set()
    count = 0
    for rec in records:
        n, M = rec['n'], rec['M']
        D = lcm(120, *range(1, n))
        assert rec['D'] == D and M > 0 and M % D == M % n == 0
        table = rec['witnesses']
        # The t satisfying 120 | t and all d < n divide t are exactly multiples of D.
        assert set(table) == {str(t) for t in range(0, M, D) if t % n}
        for key, (p, r) in table.items():
            t = int(key)
            assert 0 <= t < M and t % n and all(t % d == 0 for d in range(1, n))
            assert M % (p-1) == 0 and t % (p-1) == r
            if (p, r) not in used:
                check_pair(p, r)
                used.add((p, r))
            count += 1
    print("Independent verification passed")
    print("Nonvacuous first gaps through 100:", len(records))
    print("Residue classes:", count, "distinct pairs:", len(used), "largest prime:", max(used)[0])
    print("LCM through 100:", lcm(*range(1, 101)))


if __name__ == '__main__':
    main()

