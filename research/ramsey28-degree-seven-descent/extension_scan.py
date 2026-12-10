import gzip
import hashlib
import json
import subprocess
import time
from collections import Counter
from itertools import combinations
from pathlib import Path

import networkx as nx


ROOT = Path(__file__).resolve().parent
FIELDS = ('graphs_with_candidates', 'candidates', 'graphs_with_extensions', 'extensions',
          'graphs_with_saturated_candidates', 'saturated_candidates',
          'graphs_with_saturated_extensions', 'saturated_extensions')


def oracle(graph):
    independent_sevens = []
    for clique in nx.enumerate_all_cliques(nx.complement(graph)):
        if len(clique) > 7:
            break
        if len(clique) == 7:
            independent_sevens.append(set(clique))
    eligible = {v for v, degree in graph.degree() if degree <= 6}
    counts = [0, 0, 0, 0]
    for chosen in independent_sevens:
        if not chosen <= eligible:
            continue
        extends = all(chosen & other for other in independent_sevens)
        grown = graph.copy()
        grown.add_edges_from((27, v) for v in chosen)
        saturated = all(set(grown[u]) & set(grown[v]) for u, v in nx.non_edges(grown))
        counts[0] += 1
        counts[1] += extends
        counts[2] += saturated
        counts[3] += extends and saturated
    return (graph.number_of_edges(), *counts)


def scan(payload):
    data = subprocess.run([str(ROOT / 'extension_scan.exe')], input=payload,
                          stdout=subprocess.PIPE, check=True).stdout
    return [tuple(map(int, line.split())) for line in data.splitlines()]


def saturation_witnesses(lines, rows):
    witnesses = []
    for index, (line, row) in enumerate(zip(lines, rows, strict=True)):
        edges, _, _, saturated, _ = row
        if not saturated:
            continue
        graph = nx.from_graph6_bytes(line)
        eligible = [v for v, degree in graph.degree() if degree <= 6]
        before = len(witnesses)
        for chosen in combinations(eligible, 7):
            if any(graph.has_edge(u, v) for u, v in combinations(chosen, 2)):
                continue
            grown = graph.copy()
            grown.add_edges_from((27, v) for v in chosen)
            if any(not (set(grown[u]) & set(grown[v])) for u, v in nx.non_edges(grown)):
                continue
            remainder = graph.subgraph(sorted(set(graph) - set(chosen)))
            degree_sequence = sorted((degree for _, degree in remainder.degree()), reverse=True)
            center = next((v for v, degree in remainder.degree() if degree >= 7), None)
            if center is None:
                blocking = next(clique for clique in nx.enumerate_all_cliques(nx.complement(remainder))
                                if len(clique) == 7)
            else:
                blocking = sorted(remainder[center])[:7]
            assert set(chosen).isdisjoint(blocking) and len(set(blocking)) == 7
            assert all(not graph.has_edge(u, v) for u, v in combinations(blocking, 2))
            witnesses.append({
                'source_line_1_based': index + 1, 'graph6': line.decode('ascii'), 'edges': edges,
                'A': list(chosen), 'B': sorted(blocking), 'neighborhood_center': center,
                'remainder_vertex_order': sorted(remainder),
                'remainder_graph6': nx.to_graph6_bytes(remainder, nodes=sorted(remainder),
                                                      header=False).decode('ascii').strip(),
                'remainder_edges': remainder.number_of_edges(),
                'remainder_degrees_descending': degree_sequence,
            })
        assert len(witnesses) - before == saturated, index
    return witnesses


def main():
    started = time.perf_counter()
    compressed = (ROOT / 'r38_27.g6.gz').read_bytes()
    raw = gzip.decompress(compressed)
    lines = raw.splitlines()
    assert len(lines) == len(set(lines)) == 477142
    counts_by_edges = {}
    samples = {}
    rows = scan(raw)
    assert len(rows) == len(lines)
    for index, (line, row) in enumerate(zip(lines, rows, strict=True)):
        edges, candidates, extensions, saturated, saturated_extensions = row
        assert len(line) == 60 and line[0] == ord('Z') and (line[-1] - 63) & 7 == 0
        assert edges == sum((char - 63).bit_count() for char in line[1:])
        assert saturated_extensions <= min(saturated, extensions) <= candidates
        assert saturated <= candidates and extensions <= candidates
        counts = counts_by_edges.setdefault(edges, Counter())
        counts['graphs'] += 1
        for name, value in zip(FIELDS, (bool(candidates), candidates, bool(extensions), extensions,
                                       bool(saturated), saturated, bool(saturated_extensions),
                                       saturated_extensions), strict=True):
            counts[name] += value
        samples.setdefault((edges, bool(candidates), bool(extensions), bool(saturated)), index)

    sample_ids = sorted(set(samples.values()) | set(range(0, len(lines), 50000)))
    for index in sample_ids:
        assert oracle(nx.from_graph6_bytes(lines[index])) == rows[index], index

    # The remainder after removing the seven isolates is a clique.
    positive = nx.disjoint_union(nx.empty_graph(7), nx.complete_graph(20))
    # Vertices 0..6 pass the common-neighbor tests, with vertices 7..13 blocking extension.
    saturated_case = nx.complete_graph(range(14, 27))
    saturated_case.add_edges_from((v, u) for v in range(7, 14) for u in range(14, 27))
    saturated_case.add_edges_from((v % 7, v) for v in range(7, 27))
    synthetic_cases = [positive, saturated_case]
    synthetic = b''.join(nx.to_graph6_bytes(graph, header=False) for graph in synthetic_cases)
    synthetic_rows = scan(synthetic)
    assert [oracle(graph) for graph in synthetic_cases] == synthetic_rows
    assert synthetic_rows[0][2] > 0 and synthetic_rows[1][3:] == (1, 0)

    totals = sum(counts_by_edges.values(), Counter())
    witnesses = saturation_witnesses(lines, rows)
    assert len(witnesses) == totals['saturated_candidates']
    witness_data = {
        'vertex_labels': '0-based Graph6 order',
        'remainder_max_degree_histogram': dict(sorted(Counter(
            entry['remainder_degrees_descending'][0] for entry in witnesses).items())),
        'witnesses': witnesses,
    }
    (ROOT / 'extension_scan.witnesses.json').write_text(
        json.dumps(witness_data, indent=2) + '\n', encoding='utf-8')
    candidate_edges = sorted(edges for edges, counts in counts_by_edges.items() if counts['candidates'])
    report = {
        'compressed_sha256': hashlib.sha256(compressed).hexdigest(),
        'data_sha256': hashlib.sha256(raw).hexdigest(),
        'wall_seconds': round(time.perf_counter() - started, 3),
        'networkx_validated_catalogue_rows': len(sample_ids),
        'networkx_validated_synthetic_rows': [list(row) for row in synthetic_rows],
        'candidate_edge_counts': candidate_edges,
        'totals': {field: totals[field] for field in ('graphs', *FIELDS)},
        'by_edges': dict(sorted(counts_by_edges.items())),
    }
    (ROOT / 'extension_scan.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(report['totals']), report['wall_seconds'], flush=True)


if __name__ == '__main__':
    main()
