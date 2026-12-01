"""Finite integer checks for the 2-full part in Erdos Problem 367."""

from itertools import accumulate
from math import isqrt, prod


def two_full_parts(limit: int) -> list[int]:
    """Multiply in p² at multiples of p² and one more p at each higher power."""
    parts = [1] * (limit + 1)
    prime = bytearray(b"\x01") * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if not prime[p]:
            continue
        square = p * p
        prime[square : limit + 1 : p] = bytes((limit - square) // p + 1)
        for m in range(square, limit + 1, square):
            parts[m] *= square
        power = square * p
        while power <= limit:
            for m in range(power, limit + 1, power):
                parts[m] *= p
            power *= p
    return parts


def two_full_part_trial(m: int) -> int:
    """Factor by trial division and retain exactly the prime powers with exponent ≥ 2."""
    part = 1
    d = 2
    while d * d <= m:
        power = 1
        while m % d == 0:
            m //= d
            power *= d
        if power >= d * d:
            part *= power
        d = 3 if d == 2 else d + 2
    return part


def check_windows(parts: list[int], first: int, last: int) -> None:
    triple_count = 0
    for n in range(first, last + 1):
        exceeds_cube = prod(parts[n : n + 3]) > n**3
        powerful_triple = all(parts[m] == m for m in range(n, n + 3))
        assert exceeds_cube == powerful_triple, n
        triple_count += powerful_triple
    print(f"triple criterion: {last - first + 1} checks, {triple_count} powerful triples")

    for k in (3, 4, 6):
        counts = {r: 0 for r in (1, 2, 3)}
        maxima = {r: None for r in counts}
        for n in range(first, last + 1):
            window = prod(parts[n : n + k])
            for r in counts:
                lhs, rhs = window**r, n ** (2 * r + 1)
                if lhs > rhs:
                    counts[r] += 1
                    maxima[r] = (n, lhs, rhs)
        for r in counts:
            print(f"k={k} r={r}: violations={counts[r]}, max_start/lhs/rhs={maxima[r]}")


def large_square_tail(X: int, D: int) -> tuple[bytearray, int]:
    """Mark 1 ≤ m ≤ X with a square divisor d² for an integer d > D."""
    marked = bytearray(X + 1)
    sum_of_multiples = 0
    for d in range(D + 1, isqrt(X) + 1):
        square = d * d
        count = X // square
        marked[square : X + 1 : square] = b"\x01" * count
        sum_of_multiples += count
    return marked, sum_of_multiples


def check_tail(X: int, D: int, k: int) -> None:
    marked, sum_of_multiples = large_square_tail(X, D)
    count = sum(marked)
    assert count <= sum_of_multiples <= X // D, (X, D)
    if X <= 121:
        for m in range(1, X + 1):
            assert bool(marked[m]) == any(
                m % (d * d) == 0 for d in range(D + 1, isqrt(m) + 1)
            ), (X, D, m)

    marked_extended, _ = large_square_tail(X + k, D)
    prefix = list(accumulate(marked_extended, initial=0))
    starts = sum(prefix[n + k] > prefix[n] for n in range(1, X))
    assert starts <= k * prefix[-1] <= k * (X + k) // D, (X, D, k)
    print(
        f"X={X} D={D} k={k}: tail={count} <= sum={sum_of_multiples} <= {X // D}; "
        f"window starts={starts} <= {k * (X + k) // D}"
    )


def main() -> None:
    first, last = 4, 200_000
    parts = two_full_parts(last + 5)
    for m in range(1, 5_001):
        assert parts[m] == two_full_part_trial(m), m
    print("trial division agrees with the prime-power sieve for m=1..5000")
    print(f"window starts checked: n={first}..{last}")
    check_windows(parts, first, last)

    for X, D, k in (
        (0, 1, 1),
        (1, 1, 3),
        (100, 10, 3),
        (121, 10, 3),
        (1000, 1, 1),
        (1000, 2, 3),
        (10_000, 5, 4),
        (100_000, 20, 6),
        (200_000, 100, 6),
        (200_000, 500, 6),
    ):
        check_tail(X, D, k)
    print("All assertions passed within the stated finite ranges.")


if __name__ == "__main__":
    main()
