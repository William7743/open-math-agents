"""Audit the OEIS A068192 table and search for probable witnesses for H3.

Run with Python 3.10+ and gmpy2. The table is input data. The trial-division
checks prove small-number facts about that data, independently of the OEIS
recurrence. The continuation is conditional on the table and probable-prime
checks. This is not a proof of H1, H2, or H3.
"""

import argparse
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
from time import monotonic

import gmpy2


def primes_through(limit):
    """Use exact trial division for small integers."""
    primes = []
    for value in range(2, limit + 1):
        limit_for_value = isqrt(value)
        for prime in primes:
            if prime > limit_for_value:
                primes.append(value)
                break
            if value % prime == 0:
                break
        else:
            primes.append(value)
    return primes


def coverage_threshold(n):
    return 2 * isqrt(isqrt(n ** 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=int, default=10)
    parser.add_argument("--seconds", type=float, default=120)
    args = parser.parse_args()
    source = Path(__file__).with_name("oeis-table.txt").read_bytes()
    rows = [tuple(map(int, line.split())) for line in source.decode("ascii").splitlines() if line.strip()]
    if [index for index, _ in rows] != list(range(1, 1001)):
        raise ValueError("Expected the one-based OEIS indices 1 through 1000")
    terms = [value for _, value in rows]
    primes = primes_through(max(50000, max(terms)))
    term_set = set(terms)
    if len(term_set) != len(terms) or term_set.difference(primes):
        raise ValueError("The table does not consist of distinct primes")
    least_missing = next(prime for prime in primes if prime not in term_set)
    threshold = coverage_threshold(len(terms))
    previous_prime = max(prime for prime in primes if prime < least_missing)
    f = gmpy2.mpz(4 * prod(terms))
    print(f"table_sha256={sha256(source).hexdigest()}")
    print(f"table_rows={len(terms)} distinct_prime_terms={len(term_set)} "
          f"largest_term={max(terms)} last_covered_prime={previous_prime} "
          f"integer_coverage_max={least_missing - 1} least_missing_prime={least_missing}")
    print(f"n={len(terms)} H2_threshold={threshold} "
          f"H2_threshold_covered_in_table={threshold < least_missing} "
          f"f_bits={f.bit_length()} f_decimal_digits={len(str(f))}")
    print(f"gmpy2={gmpy2.version()} GMP={gmpy2.mp_version()} "
          "test=is_probab_prime reps=25 status_1=probable status_2=definite")
    print("Continuation is conditional on OEIS prefix and any earlier probable-prime results.")
    deadline = monotonic() + args.seconds
    for n in range(len(terms), len(terms) + args.rows):
        bound = (coverage_threshold(n) + 1) ** 2
        residues = [(prime, int(f % prime)) for prime in primes[1:]]
        for distance in range(3, bound, 2):
            if monotonic() >= deadline:
                print(f"Stopped at the time limit during n={n}, before d={distance}.")
                return
            if any(distance % prime == residue for prime, residue in residues):
                continue
            candidate = f - distance
            status = gmpy2.is_probab_prime(candidate, 25)
            if status:
                print(f"n={n} OEIS_next_index={n + 1} d={distance} "
                      f"bound={bound} f_bits={f.bit_length()} "
                      f"status={status} p_hex_sha256={sha256(format(candidate, 'x').encode()).hexdigest()}",
                      flush=True)
                f *= distance
                break
        else:
            print(f"n={n} no probable-prime witness found in 1 < d < {bound}")
            return


if __name__ == "__main__":
    main()

