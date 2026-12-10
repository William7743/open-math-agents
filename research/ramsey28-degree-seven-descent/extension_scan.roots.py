import json
from collections import Counter
from math import comb
from pathlib import Path

import networkx as nx


root = Path(__file__).resolve().parent
data = json.loads((root / 'extension_scan.witnesses.json').read_text(encoding='utf-8'))
survivors = {}
certificates = []
rooted = {}
for witness in data['witnesses']:
    graph = nx.from_graph6_bytes(witness['graph6'].encode('ascii'))
    graph.add_edges_from((27, v) for v in witness['A'])
    neighbors = {v: set(graph[v]) for v in graph}
    degree_seven = [v for v in graph if len(neighbors[v]) == 7]
    scores = {}
    for v in degree_seven:
        overlap = [len(neighbors[v] & neighbors[u]) for u in graph if u != v]
        frequency = tuple(overlap.count(k) for k in range(1, 8))
        scores[v] = {
            'four_cycles': sum(comb(k, 2) for k in overlap),
            'one_common_neighbor': frequency[0],
            'two_common_neighbors': frequency[1],
            'one_then_two_common_neighbors': frequency[:2],
            'common_neighbor_histogram_ascending': frequency,
            'common_neighbor_histogram_descending': frequency[::-1],
            'degree_7_neighbors': sum(len(neighbors[u]) == 7 for u in neighbors[v]),
            'sum_neighbor_degrees': sum(len(neighbors[u]) for u in neighbors[v]),
            'maximum_common_neighbors': max(overlap),
            'number_maximum_common_neighbors': overlap.count(max(overlap)),
            'identical_neighborhoods': overlap.count(7),
            'common_neighbor_3sets': sum(comb(k, 3) for k in overlap),
            'common_neighbor_4sets': sum(comb(k, 4) for k in overlap),
        }
        for k in range(3, 8):
            scores[v][f'{k}_common_neighbors'] = frequency[k - 1]
    label = {'source_line_1_based': witness['source_line_1_based'], 'A': witness['A']}
    competitor = min(degree_seven, key=lambda v: scores[v]['one_common_neighbor'])
    chosen_count = scores[27]['one_common_neighbor']
    competitor_count = scores[competitor]['one_common_neighbor']
    assert competitor_count < chosen_count
    certificates.append({**label, 'graph6': witness['graph6'], 'root_score': chosen_count,
                         'competitor': competitor, 'competitor_score': competitor_count})
    nx.set_node_attributes(graph, {v: v == 27 for v in graph}, 'root')
    rooted[(label['source_line_1_based'], tuple(label['A']))] = (label, graph)
    for key, score in scores[27].items():
        values = [vertex_scores[key] for vertex_scores in scores.values()]
        for name, select in (('min', min), ('max', max)):
            selected = survivors.setdefault(key, {}).setdefault(name, [])
            if score == select(values):
                selected.append(label)

report = {key: {order: {'count': len(matches), 'matches': matches} for order, matches in result.items()}
          for key, result in survivors.items()}

for result in report.values():
    for case in result.values():
        if not 1 <= case['count'] <= 4:
            continue
        classes = []
        for match in case['matches']:
            _, graph = rooted[(match['source_line_1_based'], tuple(match['A']))]
            for representative, members in classes:
                if nx.is_isomorphic(graph, representative, node_match=lambda u, v: u['root'] == v['root']):
                    members.append(match)
                    break
            else:
                classes.append((graph, [match]))
        case['rooted_isomorphism_classes'] = [members for _, members in classes]

(root / 'extension_scan.roots.json').write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
(root / 'extension_scan.root-certificates.json').write_text(
    json.dumps(certificates, indent=2) + '\n', encoding='utf-8')
for key, result in report.items():
    print(key, result['min']['count'], result['max']['count'])
