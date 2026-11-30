"""Compare directed three-cut reconnections, undirected 3-opt, and all Hamilton cycles."""

from collections import Counter, defaultdict
from itertools import combinations

from SheehanScan import edge, residual_factors, small_cuts, vertices, violating_cut


def cycle_edges(order):
    return frozenset(edge(u, v) for u, v in zip(order, order[1:] + order[:1]))


def candidates(n, c, c_neighbors):
    chord_neighbors = [((1 << n) - 1) ^ (1 << v) ^ c_neighbors[v] for v in range(n)]
    cuts = small_cuts(n, c)
    for components in residual_factors(chord_neighbors):
        if len(components) < 2:
            continue
        f = frozenset().union(*(cycle_edges(component) for component in components))
        if any(edge((u + 1) % n, (v + 1) % n) in f for u, v in f):
            continue
        masks = [sum(1 << v for v in component) for component in components]
        if violating_cut(cuts, masks, f) is None:
            yield components, f


def hamilton_cycles(c_neighbors, f_neighbors):
    n = len(c_neighbors)

    def search(path, unseen, chord_count):
        last = path[-1]
        if not unseen:
            if path[1] < last and (c_neighbors[last] | f_neighbors[last]) & 1:
                yield chord_count + (f_neighbors[last] & 1), path
            return
        for v in vertices(unseen & (c_neighbors[last] | f_neighbors[last])):
            bit = 1 << v
            yield from search(path + (v,), unseen ^ bit, chord_count + bool(f_neighbors[last] & bit))

    yield from search((0,), (1 << n) - 2, 0)


def directed_reconnections(n, c, f):
    witnesses = {}
    for x, y, z in combinations(range(n), 3):
        cuts = {edge(u, (u + 1) % n) for u in (x, y, z)}
        added = {edge(x, (y + 1) % n), edge(y, (z + 1) % n), edge(z, (x + 1) % n)}
        if added <= f:
            witnesses[(c - cuts) | added] = (x, y, z)
    return witnesses


def endpoint_multiset(edges):
    return tuple(sorted(v for e in edges for v in e))


def connected(edges):
    reachable = {0}
    while True:
        expanded = reachable | {v for u, v in edges if u in reachable} | {u for u, v in edges if v in reachable}
        if expanded == reachable:
            return all(u in reachable and v in reachable for u, v in edges)
        reachable = expanded


def undirected_reconnections(c, f):
    added_by_endpoints = defaultdict(list)
    for added in combinations(f, 3):
        added_by_endpoints[endpoint_multiset(added)].append(added)
    witnesses = set()
    for cuts in combinations(c, 3):
        for added in added_by_endpoints.get(endpoint_multiset(cuts), ()):
            proposed = (c - set(cuts)) | set(added)
            if connected(proposed):
                witnesses.add(proposed)
    return witnesses


def scan(n):
    c = cycle_edges(tuple(range(n)))
    c_neighbors = [1 << ((v - 1) % n) | 1 << ((v + 1) % n) for v in range(n)]
    minimum_counts = Counter()
    cycle_counts = Counter()
    candidate_counts_by_chord_count = Counter()
    coverage = Counter()
    pattern_coverage = Counter()
    pattern_minimum = Counter()
    first_for_minimum = {}
    first_for_coverage = {}
    no_three_chord = []
    for components, f in candidates(n, c, c_neighbors):
        f_neighbors = [0] * n
        for u, v in f:
            f_neighbors[u] |= 1 << v
            f_neighbors[v] |= 1 << u
        paths = sorted(hamilton_cycles(c_neighbors, f_neighbors))
        assert paths[0] == (0, tuple(range(n))) and all(count != 0 for count, _ in paths[1:])
        second_paths = paths[1:]
        minimum, shortest = second_paths[0]
        added = sorted(cycle_edges(shortest) - c)
        three_chord_paths = {cycle_edges(path) for count, path in second_paths if count == 3}
        directed = directed_reconnections(n, c, f)
        undirected = undirected_reconnections(c, f)
        assert set(directed) <= undirected == three_chord_paths

        chord_counts = Counter(count for count, _ in second_paths)
        cycle_counts.update(chord_counts)
        candidate_counts_by_chord_count.update(chord_counts.keys())
        minimum_counts[minimum] += 1
        method = ('directed' if directed else 'undirected_only' if undirected else 'no_three_chord')
        coverage[method] += 1
        pattern = tuple(sorted(map(len, components)))
        pattern_coverage[pattern, method] += 1
        pattern_minimum[pattern, minimum] += 1
        example = dict(F=components, minimum=minimum, second_hamilton=shortest, added=added,
                       chord_histogram=dict(sorted(chord_counts.items())))
        if directed:
            directed_edges, cuts = min(directed.items(), key=lambda item: item[1])
            example['directed_cuts'] = cuts
            example['directed_hamilton'] = next(path for count, path in second_paths
                                                if count == 3 and cycle_edges(path) == directed_edges)
        if not undirected:
            no_three_chord.append((components, all((u - v) % 2 == 0 for u, v in f)))
        first_for_minimum.setdefault(minimum, example)
        first_for_coverage.setdefault(method, example)

    print(f'n={n} candidates={sum(minimum_counts.values())}', flush=True)
    print(f'  coverage={dict(sorted(coverage.items()))}', flush=True)
    print(f'  minimum_new_chords={dict(sorted(minimum_counts.items()))}', flush=True)
    print(f'  candidate_counts_by_chord_count={dict(sorted(candidate_counts_by_chord_count.items()))}', flush=True)
    print(f'  total_second_cycles_by_chord_count={dict(sorted(cycle_counts.items()))}', flush=True)
    print(f'  coverage_by_pattern={dict(sorted(pattern_coverage.items()))}', flush=True)
    print(f'  minimum_new_chords_by_pattern={dict(sorted(pattern_minimum.items()))}', flush=True)
    print(f'  no_three_chord (F, all chords parity-preserving)={no_three_chord}', flush=True)
    for minimum, example in sorted(first_for_minimum.items()):
        print(f'  first minimum={minimum}: {example}', flush=True)
    for method, example in sorted(first_for_coverage.items()):
        print(f'  first coverage={method}: {example}', flush=True)
    return sum(minimum_counts.values())


if __name__ == '__main__':
    for n, expected in [(9, 12), (10, 307)]:
        actual = scan(n)
        assert actual == expected
    print('Full Hamilton DFS and independent undirected three-cut reconnection agree for all 319 candidates.')
