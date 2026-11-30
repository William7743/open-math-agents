"""Run the independent finite audit with ``python SheehanCrosscheck.py``.

Keep this script alongside SheehanScan.py. Only the standard library is needed.
"""

from functools import cache
from itertools import combinations

from SheehanScan import (
    find_dominators,
    independent_sets,
    residual_factors,
    second_hamilton,
    small_cuts,
    violating_cut,
)


def cycle_edges(cycle):
    return frozenset(tuple(sorted((u, v))) for u, v in zip(cycle, cycle[1:] + cycle[:1]))


def factors_by_degree(cycle, n):
    """Complete degree two at each vertex using only edges to later vertices."""
    degree = [0] * n

    def visit(u, chosen):
        if u == n:
            yield frozenset(chosen)
            return
        forward = [v for v in range(u + 1, n) if (u, v) not in cycle and degree[v] < 2]
        for targets in combinations(forward, 2 - degree[u]):
            for v in targets:
                degree[v] += 1
            yield from visit(u + 1, chosen + [(u, v) for v in targets])
            for v in targets:
                degree[v] -= 1

    return set(visit(0, []))


def has_violating_cut(n, edges, components):
    for size in range(2, n - 1):
        for vertices in combinations(range(n), size):
            side = set(vertices)
            crossing = sum((u in side) != (v in side) for u, v in edges)
            if crossing <= 4 and not (
                any(component <= side for component in components)
                and any(component.isdisjoint(side) for component in components)
            ):
                return True
    return False


def adjacency(n, edges):
    neighbors = [set() for _ in range(n)]
    for u, v in edges:
        neighbors[u].add(v)
        neighbors[v].add(u)
    return neighbors


def adjacency_masks(neighbors):
    return [sum(1 << v for v in neighborhood) for neighborhood in neighbors]


def count_hamilton(neighbors):
    """Count oriented Hamilton circuits rooted at vertex zero by subset DP."""

    @cache
    def count_paths(last, remaining):
        if not remaining:
            return int(0 in neighbors[last])
        return sum(count_paths(v, remaining - {v}) for v in neighbors[last] & remaining)

    return count_paths(0, frozenset(range(1, len(neighbors))))


def audit(n, expected_survivors):
    cycle = cycle_edges(tuple(range(n)))
    cycle_neighbors = adjacency_masks(adjacency(n, cycle))
    chord_neighbors = [((1 << n) - 1) ^ (1 << u) ^ cycle_neighbors[u] for u in range(n)]
    factors = [
        (frozenset().union(*(cycle_edges(component) for component in parts)), parts)
        for parts in residual_factors(chord_neighbors)
    ]
    by_degree = factors_by_degree(cycle, n)
    assert len(factors) == len(by_degree) and {edges for edges, _ in factors} == by_degree

    cuts = small_cuts(n, cycle)
    independent = list(independent_sets(n, cycle_neighbors))
    independent_by_combinations = [
        set(subset)
        for size in range(1, n // 2 + 1)
        for subset in combinations(range(n), size)
        if not any(u in subset and v in subset for u, v in cycle)
    ]
    assert set(independent) == {sum(1 << v for v in subset) for subset in independent_by_combinations}

    survivors = 0
    for residual, parts in factors:
        shifted = {tuple(sorted(((u + 1) % n, (v + 1) % n))) for u, v in residual}
        if len(parts) < 2 or residual & shifted:
            continue
        edges = cycle | residual
        failed_cut = has_violating_cut(n, edges, list(map(set, parts)))
        component_masks = [sum(1 << u for u in component) for component in parts]
        assert failed_cut == (violating_cut(cuts, component_masks, residual) is not None)
        if failed_cut:
            continue

        survivors += 1
        residual_neighbors = adjacency(n, residual)
        residual_masks = adjacency_masks(residual_neighbors)
        hamilton = second_hamilton(cycle_neighbors, residual_masks)
        assert (count_hamilton(adjacency(n, edges)) > 2) == (hamilton is not None)
        if hamilton is not None:
            assert len(hamilton) == n and set(hamilton) == set(range(n))
            assert cycle_edges(hamilton) <= edges and cycle_edges(hamilton) != cycle

        closed = any(all(u in s or residual_neighbors[u] & s for u in range(n))
                     for s in independent_by_combinations)
        total = any(all(residual_neighbors[u] & s for u in range(n))
                    for s in independent_by_combinations)
        actual_closed, actual_total = find_dominators(n, independent, residual_masks)
        assert (actual_closed is not None, actual_total is not None) == (closed, total)
        for actual, is_total in [(actual_closed, False), (actual_total, True)]:
            if actual is not None:
                subset = set(actual)
                assert subset in independent_by_combinations
                assert all(residual_neighbors[u] & subset or (u in subset and not is_total) for u in range(n))

        matching = any(len({u for edge in subset for u in edge}) == n
                       for subset in combinations(residual, n // 2))
        assert matching == all(len(component) % 2 == 0 for component in parts)

    assert survivors == expected_survivors
    print(f'n={n}: exact factor set agrees ({len(factors)}); all cuts agree; '
          f'Hamilton cycles, domination, and matching agree on {survivors} survivors')


if __name__ == '__main__':
    for n, expected in [(5, 0), (6, 0), (7, 0), (8, 0), (9, 12), (10, 307)]:
        audit(n, expected)
