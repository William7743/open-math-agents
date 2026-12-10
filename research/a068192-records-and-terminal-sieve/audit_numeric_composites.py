"""Generate or replay exact compositeness certificates for d=2 through 7102."""

import argparse
import json
from hashlib import sha256
from math import prod
from pathlib import Path
from time import monotonic

import gmpy2


DIRECTORY = Path(__file__).resolve().parent
TABLE_DIGEST = "83453daa7b5a2baa0127205b285f50e7ce3808897690e7cbf8f8b9e61cf62c7a"
DISTANCES = range(2, 7103)
PROOF_PATH = DIRECTORY / "audit_numeric_composites.json"


def table_product():
    source = (DIRECTORY / "oeis-table.txt").read_bytes()
    if sha256(source).hexdigest() != TABLE_DIGEST:
        raise ValueError("Unexpected table SHA-256")
    rows = [tuple(map(int, line.split())) for line in source.splitlines() if line.strip()]
    if [index for index, _ in rows] != list(range(1, 1001)):
        raise ValueError("Expected OEIS indices 1 through 1000")
    return gmpy2.mpz(4 * prod(value for _, value in rows))


def generate(f):
    from audit_numeric import primes_through

    sieve = {}
    for prime in primes_through(50000):
        residue = int(f % prime)
        first = DISTANCES.start + (residue - DISTANCES.start) % prime
        for d in range(first, DISTANCES.stop, prime):
            sieve.setdefault(d, prime)
    witnesses = []
    for d in DISTANCES:
        if d in sieve:
            witnesses.append(sieve[d])
            continue
        candidate = f - d
        for base in range(2, 51):
            common = int(gmpy2.gcd(base, candidate))
            if 1 < common < candidate:
                witnesses.append(common)
                break
            if common == 1 and gmpy2.powmod(base, candidate - 1, candidate) != 1:
                witnesses.append(-base)
                break
        else:
            raise ValueError(f"No compositeness witness found for d={d}")
    PROOF_PATH.write_text(json.dumps({"table_sha256": TABLE_DIGEST, "first_d": DISTANCES.start,
                                      "witnesses": witnesses}, separators=(",", ":")) + "\n",
                          encoding="ascii")
    print(f"Generated {len(witnesses)} witnesses", flush=True)


def replay(f):
    proof = json.loads(PROOF_PATH.read_text(encoding="ascii"))
    witnesses = proof["witnesses"]
    if (proof["table_sha256"] != TABLE_DIGEST or proof["first_d"] != DISTANCES.start
            or len(witnesses) != len(DISTANCES)):
        raise ValueError("Certificate has the wrong table snapshot or offset range")
    factors = 0
    for d, witness in zip(DISTANCES, witnesses, strict=True):
        candidate = f - d
        if type(witness) is not int:
            raise ValueError(f"Noninteger witness at d={d}")
        if witness > 0:
            valid = 1 < witness < candidate and candidate % witness == 0
            factors += 1
        else:
            base = -witness
            valid = (1 < base < candidate and gmpy2.gcd(base, candidate) == 1
                     and gmpy2.powmod(base, candidate - 1, candidate) != 1)
        if not valid:
            raise ValueError(f"Invalid witness at d={d}")
    print(f"Verified {len(witnesses)} composite integers: d=2..7102, "
          f"proper divisors={factors}, Fermat witnesses={len(witnesses) - factors}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    start = monotonic()
    f = table_product()
    if args.generate:
        generate(f)
    else:
        replay(f)
    print(f"Elapsed seconds: {monotonic() - start:.1f}")


if __name__ == "__main__":
    main()
