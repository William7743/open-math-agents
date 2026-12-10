"""Cross-check the C++ census with independent enumerations up to 10^16."""

from itertools import product
from math import isqrt
from pathlib import Path


def output_indices(filename):
    rows = Path(filename).read_text(encoding="utf-8-sig").splitlines()[3:-1]
    return {int(row.split()[0]) for row in rows}


def by_digit_product(digits):
    indices = {0}
    for choices in product("01", repeat=digits):
        mask = int("".join(choices))
        if mask == 0:
            continue
        for digit in range(1, 10):
            discriminant = 8 * digit * mask + 1
            root = isqrt(discriminant)
            if root * root == discriminant:
                indices.add((root - 1) // 2)
    return indices


def by_index(bound):
    indices = set()
    for m in range((isqrt(8 * (bound - 1) + 1) - 1) // 2 + 1):
        triangular = m * (m + 1) // 2
        if len(set(str(triangular)) - {"0"}) <= 1:
            indices.add(m)
    return indices


reported = output_indices("census24-16.log")
assert reported == output_indices("census24-16-unfiltered.log") == by_digit_product(16)
print(f"T < 10^16: independent itertools.product + math.isqrt agrees on all {len(reported)} solutions.")

prefix = {m for m in reported if m * (m + 1) // 2 < 10**12}
assert prefix == by_index(10**12)
print(f"T < 10^12: direct forward enumeration of every m <= 1414213 agrees on all {len(prefix)} solutions.")
