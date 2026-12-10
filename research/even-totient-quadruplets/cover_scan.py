"""Exact coverage of even indices by fixed prime quadruplets, using inverse totient fibers."""

from collections import defaultdict
from math import isqrt
from itertools import combinations
import json
from pathlib import Path

LO, HI = 50002, 100000


def sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p :: p] = bytes((limit - p * p) // p + 1)
    return prime


def totients(n):
    f = list(range(n + 1))
    for i in range(2, n + 1):
        if f[i] == i:
            for j in range(i, n + 1, i):
                f[j] -= f[j] // i
    return f


def main():
    prime = sieve(3 * HI + 8)
    phi = totients(HI)
    xs = defaultdict(list)
    for x in range(1, HI):
        xs[(phi[x], x % 2)].append(x // 2)
    masks = {key: sum(1 << i for i in arr) for key, arr in xs.items()}
    left, right = LO // 2, HI // 2
    goal = ((1 << (right - left + 1)) - 1) << left
    covered = 0
    sets = {}
    last = None
    capped = None
    optimal_start = None
    for s in range(12, 3 * HI + 1, 30):
        if not all(prime[s + r] for r in (-1, 1, 5, 7)):
            continue
        reachable = 0
        for (d, parity), arr in xs.items():
            partners = masks.get((s - 3 * d, parity))
            if partners:
                for x in arr:
                    reachable |= partners << (x + parity)
        subset = reachable & goal
        if subset:
            sets[s] = subset
            if (goal ^ covered) & subset:
                last = (goal ^ covered) & subset
            covered |= subset
        if covered == goal and capped is None:
            capped = dict(sets)
            optimal_start = s - 1
    assert covered == goal
    full_sets = sets
    sets = capped
    worst = [2 * i for i in range(left, right + 1) if last >> i & 1]
    remaining = goal
    greedy = []
    while remaining:
        s = max(sets, key=lambda x: (sets[x] & remaining).bit_count())
        gain = (sets[s] & remaining).bit_count()
        assert gain
        greedy.append([s, gain])
        remaining &= ~sets[s]
    optimum = None
    tried = {}
    for k in range(1, len(greedy) + 1):
        ct = 0
        for cand in combinations(sets, k):
            ct += 1
            union = 0
            for s in cand:
                union |= sets[s]
            if union == goal:
                optimum = list(cand)
                break
        tried[k] = ct
        if optimum:
            break
    assert optimum
    forced = {}
    for s in optimum:
        without = 0
        for other, v in sets.items():
            if other != s:
                without |= v
        leftout = goal & ~without
        if leftout:
            forced[s] = [
                2 * ((leftout & -leftout).bit_length() - 1),
                leftout.bit_count(),
            ]

    def min_cover(options, fallback):
        center_ids = list(options)
        rows = {}
        for n2 in range(left, right + 1):
            row = tuple(i for i, v in enumerate(options.values()) if (v >> n2) & 1)
            rows.setdefault(row, 2 * n2)
        # A row allowing a subset of the centers implies any row allowing a superset.
        constraints = []
        for row in sorted(rows, key=len):
            r = frozenset(row)
            if not any(c <= r for c in constraints):
                constraints.append(r)

        def search(active, budget):
            if not active:
                return []
            if not budget:
                return None
            r = min(active, key=len)
            for c in sorted(r):
                tail = search([v for v in active if c not in v], budget - 1)
                if tail is not None:
                    return [c] + tail
            return None

        for k in range(1, len(fallback) + 1):
            sol = search(constraints, k)
            if sol is not None:
                return [center_ids[c] for c in sol], len(constraints)
        raise AssertionError()

    full_optimum, num_constraints = min_cover(full_sets, greedy)
    ans = dict(
        minimum_centers_without_start_cap=full_optimum,
        full_constraints=num_constraints,
        forced_centers_and_example=forced,
        minimum_centers_under_optimal_cap=optimum,
        combinations_checked=tried,
        first=LO,
        last=HI,
        largest_required_start=optimal_start,
        hardest_even_indices=worst,
        greedy_centers_and_new_coverage=greedy,
    )
    Path(__file__).with_name("cover_scan.json").write_text(json.dumps(ans, indent=2))
    print(
        {k: v for k, v in ans.items() if k != "hardest_even_indices"},
        "last cases",
        worst[:20],
        len(worst),
    )


if __name__ == "__main__":
    main()
