"""Check adjacent composite prime powers with left endpoint <= 10**12.

SymPy isprime is deterministic for inputs < 2**64. Use --rows to print
the complete, canonical CSV to stdout and the summary to stderr.
"""
import argparse
import hashlib
import sys
from bisect import bisect_right
from time import perf_counter

import sympy

BOUND = 10**12
ROOT = 1_000_100
LIMIT = ROOT**2
KNOWN_EXCEPTIONS = [(8, 9), (25, 27), (121, 125), (2187, 2197), (32761, 32768)]


def verify(print_rows):
    start = perf_counter()
    if LIMIT >= 2**64:
        raise ValueError("primality test outside the exact range")

    # Every p**k <= LIMIT with k >= 2 has p <= ROOT.
    powers = []
    for prime in sympy.primerange(2, ROOT + 1):
        power = prime**2
        while power <= LIMIT:
            powers.append(power)
            power *= prime
    powers.sort()
    count = bisect_right(powers, BOUND)
    if not 0 < count < len(powers):
        raise ValueError("insufficient boundary coverage")

    digest = hashlib.sha256()
    header = "left,right,prime\n"
    digest.update(header.encode("ascii"))
    if print_rows:
        sys.stdout.buffer.write(header.encode("ascii"))

    exceptions = []
    last_row = ""
    for i in range(count):
        left, right = powers[i:i + 2]
        first_odd = left + 1 + (left % 2)
        witness = next((n for n in range(first_odd, right, 2) if sympy.isprime(n)), None)
        if witness is None:
            exceptions.append((left, right))
        last_row = f"{left},{right},{witness if witness is not None else ''}\n"
        row_bytes = last_row.encode("ascii")
        digest.update(row_bytes)
        if print_rows:
            sys.stdout.buffer.write(row_bytes)

    out = sys.stderr if print_rows else sys.stdout
    print(f"sympy_version={sympy.__version__}", file=out)
    print(f"left_endpoint_bound={BOUND}", file=out)
    print(f"enumeration_limit={LIMIT}", file=out)
    print(f"prime_powers_enumerated={len(powers)}", file=out)
    print(f"pairs_checked={count}", file=out)
    print(f"pairs_with_witness={count - len(exceptions)}", file=out)
    print(f"prime_free_pairs={exceptions}", file=out)
    print(f"last_row={last_row.rstrip()}", file=out)
    print(f"canonical_csv_sha256={digest.hexdigest()}", file=out)
    print(f"elapsed_seconds={perf_counter() - start:.3f}", file=out)
    if exceptions != KNOWN_EXCEPTIONS:
        raise ValueError("computed prime-free pairs differ from the five known cases")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", action="store_true")
    verify(parser.parse_args().rows)
