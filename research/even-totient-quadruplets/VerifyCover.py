"""Independently check the prime-quadruplet cover and both optimization criteria."""
from itertools import combinations
from math import isqrt
import json
from pathlib import Path

LO, HI = 50002, 100000
CENTERS = (18912, 55332, 88812, 101112)
CAPPED_CENTERS = (34842, 55332, 67212, 69492, 79692)
HARDEST = 95448
CAP = 79692


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def totient(n):
    value = n
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            value -= value // p
            while n % p == 0:
                n //= p
        if p * p > n:
            break
    if n > 1:
        value -= value // n
    return value


def covers(center, fibers):
    bits = 0
    for d, left in fibers.items():
        right = fibers.get(center - 3 * d, ())
        for k in left:
            for j in right:
                n = k + j
                if LO <= n <= HI and n % 2 == 0:
                    bits |= 1 << ((n - LO) // 2)
    return bits


def search(rows, budget):
    if not rows:
        return ()
    if budget == 0:
        return None
    for center in sorted(min(rows, key=lambda row: (len(row), sorted(row)))):
        rest = search([row for row in rows if center not in row], budget - 1)
        if rest is not None:
            return (center, *rest)
    return None


def main():
    phi = [0] + [totient(n) for n in range(1, HI)]
    fibers = {}
    for k in range(1, HI):
        fibers.setdefault(phi[k], []).append(k)

    # Positive k,j and k+j<=HI imply 3*phi(k)+phi(j)<=3*HI-2.
    # Every center above 6 is even, divisible by 3, and 2 modulo 5
    # by applying primality to offsets -1,1,5,7.
    centers = [
        s for s in (*range(3, 7), *range(12, 3 * HI - 1, 30))
        if all(prime(s + r) for r in (-1, 1, 5, 7))
    ]
    masks = {s: covers(s, fibers) for s in centers}
    count = (HI - LO) // 2 + 1
    full = (1 << count) - 1

    def union(selected):
        result = 0
        for s in selected:
            result |= masks[s]
        return result

    assert union(CENTERS) == full
    assert union(CAPPED_CENTERS) == full
    center_set = set(centers)

    def options(n):
        return frozenset(
            s for k in range(1, n)
            if (s := 3 * phi[k] + phi[n - k]) in center_set
        )

    hardest_options = options(HARDEST)
    assert min(hardest_options) == CAP

    def obstruction(budget, eligible):
        # Add an uncovered index for each putative cover until the
        # accumulated rows alone rule out all covers of this size.
        rows = {}
        while (chosen := search(list(rows.values()), budget)) is not None:
            missing = full & ~union(chosen)
            if not missing:
                return chosen, rows
            n = LO + 2 * ((missing & -missing).bit_length() - 1)
            rows[n] = options(n) & eligible
        for n in list(rows):
            if search([row for m, row in rows.items() if m != n], budget) is None:
                del rows[n]
        return None, rows

    exact_three, three_rows = obstruction(3, center_set)
    assert exact_three is None

    below_cap = {s for s in centers if s < CAP}
    assert union(below_cap) != full
    exact_four_capped, capped_rows = obstruction(4, below_cap | {CAP})
    assert exact_four_capped is None

    # Restrict to centers below the known solution's maximum. Enumerating
    # combinations in order of their largest element certifies the optimum.
    active = [s for s in centers if s <= max(CENTERS) and masks[s]]
    for index, largest in enumerate(active):
        best = next(
            ((a, b, c, largest) for a, b, c in combinations(active[:index], 3)
             if masks[a] | masks[b] | masks[c] | masks[largest] == full),
            None,
        )
        if best:
            break
    assert best

    def serialize(rows):
        return {n: sorted(allowed) for n, allowed in rows.items()}

    evidence = {
        "indices": [LO, HI],
        "four_center_cover": CENTERS,
        "three_center_obstructions": serialize(three_rows),
        "minimum_max_start": CAP - 1,
        "hardest_index": HARDEST,
        "hardest_index_all_centers": sorted(hardest_options),
        "cover_at_minimum_max_start": CAPPED_CENTERS,
        "four_center_obstructions_at_minimum_max_start": serialize(capped_rows),
        "four_center_minimum_max_start": best[-1] - 1,
        "four_center_cover_at_its_minimum_max_start": best,
    }
    path = Path(__file__).with_suffix(".json")
    path.write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(f"Verified {count} indices with {CENTERS}.")
    print(f"Three centers fail on {len(three_rows)} certificate rows.")
    print(f"Minimum maximum start is {CAP - 1}, requiring five centers.")
    print(f"With four centers, minimum maximum start is {best[-1] - 1}.")
    print(f"Certificate: {path.name}")


if __name__ == "__main__":
    main()
