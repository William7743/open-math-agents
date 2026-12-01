"""Count primes in open square intervals and check block totals independently."""

from bisect import bisect_right
from math import isqrt, log


def primes_through(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            first = p * p
            flags[first::p] = bytes(1 + (limit - first) // p)
    return [p for p in range(2, limit + 1) if flags[p]]


def main():
    sizes = [64, 256, 512]
    primes = primes_through((4 * max(sizes)) ** 2)
    for n in sizes:
        counts = [
            bisect_right(primes, (k + 1) ** 2 - 1) - bisect_right(primes, k ** 2)
            for k in range(n, 4 * n)
        ]
        total = bisect_right(primes, (4 * n) ** 2) - bisect_right(primes, n ** 2)
        assert sum(counts) == total
        threshold = (log(2) / 12) * n / log(n)
        rich = sum(c >= threshold for c in counts)
        print(f"N={n}, intervals={len(counts)}, primes={total}, "
              f"minimum={min(counts)}, maximum={max(counts)}, "
              f"above block threshold={rich}")


if __name__ == "__main__":
    main()
