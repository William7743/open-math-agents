"""Compute the least square-root offset using a smallest-prime-factor sieve."""
from argparse import ArgumentParser
from array import array
from collections import Counter
from math import isqrt

LIMIT = 1_000_000
OFFSET_LIMIT = 4096


def smallest_factors(limit):
    factors = array("I", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factors[p] == p:
            for multiple in range(p * p, limit + 1, p):
                if factors[multiple] == multiple:
                    factors[multiple] = p
    return factors


def run(reference):
    spf = smallest_factors(2 * LIMIT + OFFSET_LIMIT)
    offsets = [p for p in range(3, OFFSET_LIMIT + 1) if spf[p] == p]
    counts = Counter()
    record = 0
    for n in range(1, LIMIT + 1):
        direct = 2 * n + 1
        p = spf[direct]
        q = direct // p
        if q > 1 and q != p and spf[q] == q:
            offset = 1
        else:
            offset = next((p for p in offsets if spf[2 * n + p] == 2 * n + p), None)
            if offset is None:
                raise ValueError(f"Increase the sieve offset limit at n={n}")
        gap = offset * (2 * n + offset)
        assert n * n + gap == (n + offset) ** 2
        if n in reference:
            assert reference.pop(n) == gap, n
        counts[offset] += 1
        if offset > record:
            print(f"record n={n} offset={offset} k={gap}")
            record = offset
    assert not reference
    assert sum(counts.values()) == LIMIT
    print(f"verified={LIMIT} direct={counts[1]} largest_first_offset={record}")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--b-file", help="optional A387940 b-file for an independent comparison")
    args = parser.parse_args()
    reference = {}
    if args.b_file:
        with open(args.b_file, encoding="utf-8") as terms:
            for line in terms:
                if line.strip() and not line.lstrip().startswith("#"):
                    n, k = map(int, line.split())
                    reference[n] = k
        print(f"reference_entries={len(reference)}")
    run(reference)