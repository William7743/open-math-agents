import csv
import sys
from bisect import bisect_right
from time import perf_counter

import sympy

BOUND = 10**12
ROOT = 1_000_100
LIMIT = ROOT**2


def audit(path):
    start = perf_counter()
    powers = []
    for prime in sympy.primerange(2, ROOT + 1):
        exponent = 2
        while (power := prime**exponent) <= LIMIT:
            powers.append(power)
            exponent += 1
    powers.sort()
    covered = bisect_right(powers, BOUND)
    if len(powers) < covered + 2:
        raise ValueError("insufficient boundary coverage")
    with open(path, encoding="ascii", newline="") as file:
        rows = csv.reader(file)
        if next(rows) != ["left", "middle", "right", "prime"]:
            raise ValueError("unexpected CSV header")
        for i, row in enumerate(rows):
            left, middle, right, witness = map(int, row)
            if i >= covered or [left, middle, right] != powers[i:i + 3]:
                raise ValueError(f"unexpected triple at row {i + 2}")
            if not left < witness < right or not sympy.isprime(witness):
                raise ValueError(f"invalid prime witness at row {i + 2}")
        if rows.line_num != covered + 1:
            raise ValueError(f"expected {covered} witness rows")
    print(f"sympy_version={sympy.__version__}")
    print(f"independently_checked_rows={covered}")
    print(f"first_witnessed_triple={powers[:3]}")
    print(f"last_witnessed_triple={powers[covered - 1:covered + 2]}")
    print(f"elapsed_seconds={perf_counter() - start:.3f}")


if __name__ == "__main__":
    audit(sys.argv[1])
