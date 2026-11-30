"""Exhaust fixed labeled cycle C and all disjoint simple residual 2-factors."""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations
from time import monotonic


class DeadlineReached(Exception):
    pass


def edge(u, v):
    return tuple(sorted((u, v)))


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def residual_factors(chord_neighbors):
    n = len(chord_neighbors)

    @cache
    def cycles(available):
        start = (available & -available).bit_length() - 1
        candidates = []

        def extend(path, remaining):
            last = path[-1]
            if (len(path) >= 3 and path[1] < last
                    and chord_neighbors[last] & (1 << start)):
                candidates.append((path, remaining))
            for v in vertices(remaining & chord_neighbors[last]):
                extend(path + (v,), remaining ^ (1 << v))

        extend((start,), available ^ (1 << start))
        return candidates

    def build(available, components):
        if not available:
            yield components
        elif available.bit_count() >= 3:
            for cycle, remaining in cycles(available):
                yield from build(remaining, components + (cycle,))

    yield from build((1 << n) - 1, ())


def small_cuts(n, cycle_edges):
    cuts = []
    full = (1 << n) - 1
    for side in range(1, full, 2):
        if not 2 <= side.bit_count() <= n - 2:
            continue
        cross = sum(((side >> u) ^ (side >> v)) & 1 for u, v in cycle_edges)
        if cross <= 4:
            cuts.append((side, full ^ side, 4 - cross))
    return cuts


def violating_cut(cuts, components, residual_edges):
    for side, other, budget in cuts:
        if (any(mask & side == mask for mask in components)
                and any(mask & other == mask for mask in components)):
            continue
        cross = 0
        for u, v in residual_edges:
            cross += ((side >> u) ^ (side >> v)) & 1
            if cross > budget:
                break
        else:
            return side
    return None


def second_hamilton(cycle_neighbors, residual_neighbors):
    n = len(cycle_neighbors)
    neighbors = [c | f for c, f in zip(cycle_neighbors, residual_neighbors)]

    def dfs(path, unseen, used_residual):
        last = path[-1]
        if not unseen:
            if neighbors[last] & 1 and (used_residual or residual_neighbors[last] & 1):
                return path
            return None
        for v in vertices(neighbors[last] & unseen):
            bit = 1 << v
            result = dfs(path + (v,), unseen ^ bit, used_residual or bool(residual_neighbors[last] & bit))
            if result is not None:
                return result
        return None

    return dfs((0,), (1 << n) - 2, False)


def independent_sets(n, cycle_neighbors):
    for mask in range(1, 1 << n):
        if all(not mask & cycle_neighbors[v] for v in vertices(mask)):
            yield mask


def find_dominators(n, masks, residual_neighbors):
    full = (1 << n) - 1
    closed = None
    total = None
    for mask in masks:
        neighbor_union = 0
        for v in vertices(mask):
            neighbor_union |= residual_neighbors[v]
        if closed is None and (neighbor_union | mask) == full:
            closed = tuple(vertices(mask))
        if neighbor_union == full:
            total = tuple(vertices(mask))
            break
    return closed, total


def scan(n, deadline):
    cycle_edges = {edge(v, (v + 1) % n) for v in range(n)}
    cycle_neighbors = [1 << ((v - 1) % n) | 1 << ((v + 1) % n) for v in range(n)]
    chord_neighbors = [((1 << n) - 1) ^ (1 << v) ^ cycle_neighbors[v] for v in range(n)]
    shifts = {e: edge((e[0] + 1) % n, (e[1] + 1) % n)
              for e in combinations(range(n), 2) if e not in cycle_edges}
    cuts = small_cuts(n, cycle_edges)
    masks = list(independent_sets(n, cycle_neighbors))
    stages = Counter({key: 0 for key in ('all', 'disconnected', 'shift_free', 'cut_condition')})
    patterns = Counter()
    closed_by_pattern = Counter()
    outcomes = Counter()
    first = {}
    complete = True
    for components in residual_factors(chord_neighbors):
        if monotonic() >= deadline:
            complete = False
            break
        stages['all'] += 1
        if len(components) == 1:
            continue
        stages['disconnected'] += 1
        residual_edges = {edge(u, component[(i + 1) % len(component)])
                          for component in components for i, u in enumerate(component)}
        if any(shifts[e] in residual_edges for e in residual_edges):
            continue
        stages['shift_free'] += 1
        component_masks = [sum(1 << v for v in component) for component in components]
        if violating_cut(cuts, component_masks, residual_edges) is not None:
            continue
        stages['cut_condition'] += 1
        pattern = tuple(sorted(map(len, components)))
        patterns[pattern] += 1
        residual_neighbors = [0] * n
        for u, v in residual_edges:
            residual_neighbors[u] |= 1 << v
            residual_neighbors[v] |= 1 << u
        hamilton = second_hamilton(cycle_neighbors, residual_neighbors)
        # Each even residual cycle has an alternating matching, and an odd
        # residual component cannot be matched using only its own edges.
        matching = all(length % 2 == 0 for length in pattern)
        closed, total = find_dominators(n, masks, residual_neighbors)
        closed_by_pattern[pattern, closed is not None] += 1
        example = dict(F=components, second_hamilton=hamilton, matching=matching,
                       closed_dominator=closed, total_dominator=total)
        first.setdefault(('pattern', pattern), example)
        for kind, found in [('second_hamilton', hamilton is not None), ('F_matching', matching),
                            ('closed_domination', closed is not None), ('total_domination', total is not None)]:
            outcomes[kind, found] += 1
            first.setdefault((kind, found), example)

    print(f'n={n} complete={complete} stages={dict(stages)}', flush=True)
    print(f'  patterns={dict(sorted(patterns.items()))}', flush=True)
    print(f'  closed_domination_by_pattern={dict(sorted(closed_by_pattern.items()))}', flush=True)
    print(f'  outcomes={dict(sorted(outcomes.items()))}', flush=True)
    for key, example in first.items():
        print(f'  first {key} = {example}', flush=True)
    return complete


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-n', type=int, default=10)
    parser.add_argument('--seconds', type=float, default=60)
    args = parser.parse_args()
    start = monotonic()
    print('C=(0,...,n-1). Cuts are in the union of C and F. Domination is in F, independence in C.', flush=True)
    for n in range(5, args.max_n + 1):
        if not scan(n, start + args.seconds):
            break
    print(f'elapsed_seconds={monotonic() - start:.3f}', flush=True)


if __name__ == '__main__':
    main()
