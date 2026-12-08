"""Check the E60 degree criterion against the ANU C4 extremal catalogue.

Run with Python 3 and NetworkX, optionally passing a local c4_all.tar.gz path.
The TSV is written alongside this script and the summary is printed to stdout.
"""

import argparse
import csv
from collections import Counter
from hashlib import sha256
from io import BytesIO
from itertools import combinations
from pathlib import Path
from subprocess import check_output
import tarfile

import networkx as nx


CATALOGUE = "https://users.cecs.anu.edu.au/~bdm/data/extremal.html"
ARCHIVE = "https://users.cecs.anu.edu.au/~bdm/data/extremal/c4_all.tar.gz"
# The complete rows of ANU's H={C4} table, indexed by orders 4 through 37.
# Each row gives (extremal edge count, number of extremal graphs).
EXPECTED = (
    (4, 1), (6, 1), (7, 4), (9, 5), (11, 5), (13, 10), (16, 2),
    (18, 11), (21, 3), (24, 2), (27, 1), (30, 2), (33, 2),
    (36, 1), (39, 1), (42, 5), (46, 1), (50, 1), (52, 13),
    (56, 1), (59, 20), (63, 9), (67, 8), (71, 7), (76, 1),
    (80, 2), (85, 1), (90, 1), (92, 9), (96, 18), (102, 1),
    (106, 1), (110, 5), (113, 11),
)
COUNT_KEYS = (
    "nonedges", "criterion_covered", "zero_paths", "one_path",
    "at_least_two_paths",
)


def count_by_nonedges(graph, n, source):
    neighbors = {u: set(graph[u]) for u in graph}
    assert not graph.is_multigraph() and not graph.is_directed(), source
    assert nx.number_of_selfloops(graph) == 0, source
    assert all(
        len(neighbors[u] & neighbors[v]) <= 1 for u, v in combinations(graph, 2)
    ), (source, "C4 found")

    # Enumerate every ordered sequence of four distinct consecutive vertices.
    # Keeping the smaller endpoint first counts each undirected path once.
    paths = Counter()
    for u in graph:
        for a in neighbors[u]:
            for b in neighbors[a] - {u}:
                for v in neighbors[b] - {a}:
                    if u < v and v not in neighbors[u]:
                        paths[u, v] += 1

    degree = {u: len(adjacent) for u, adjacent in neighbors.items()}
    neighbor_excess = {
        v: sum(degree[w] - 1 for w in adjacent)
        for v, adjacent in neighbors.items()
    }
    counts = Counter()
    for x, y in combinations(sorted(graph), 2):
        if y in neighbors[x]:
            continue
        count = paths[x, y]
        covered = (
            max(degree[x] + neighbor_excess[y], degree[y] + neighbor_excess[x])
            >= n + 1
        )
        assert not covered or count >= 2, (source, x, y, count)
        counts["nonedges"] += 1
        counts["criterion_covered"] += covered
        if count == 0:
            counts["zero_paths"] += 1
        elif count == 1:
            counts["one_path"] += 1
        else:
            counts["at_least_two_paths"] += 1
    assert counts["nonedges"] == n * (n - 1) // 2 - graph.number_of_edges(), source
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", nargs="?", type=Path)
    args = parser.parse_args()
    if args.archive:
        archive_bytes = args.archive.read_bytes()
    else:
        archive_bytes = check_output(
            ["curl", "-fLsS", "--connect-timeout", "10", "--max-time", "45", ARCHIVE]
        )
    print(f"catalogue = {CATALOGUE}")
    print(f"data_archive = {ARCHIVE}")
    print(f"archive_sha256 = {sha256(archive_bytes).hexdigest()}")
    print(f"NetworkX version = {nx.__version__}")
    print("Scope = all 34 H={C4} catalogue orders marked complete (4 to 37).")
    print("Path = three edges, all four vertices distinct, start at lower endpoint.")
    print("Criterion covered = degree(u) + sum(degree(w)-1, w adjacent to v) >= n+1")
    print("                    for at least one orientation of the nonedge {u,v}.")
    print("\t".join(("n", "m", "graphs", *COUNT_KEYS)))

    rows = []
    totals = Counter()
    with tarfile.open(fileobj=BytesIO(archive_bytes), mode="r:gz") as archive:
        for n, (m, expected_graphs) in enumerate(EXPECTED, start=4):
            filename = f"c4_n{n}e{m}.s6"
            member = archive.extractfile(filename)
            assert member is not None, filename
            with member:
                encodings = [line for line in member.read().splitlines() if line]
            assert len(encodings) == expected_graphs, (filename, len(encodings))
            assert len(set(encodings)) == expected_graphs, (filename, "duplicate encoding")
            order_counts = Counter()
            for index, encoding in enumerate(encodings, start=1):
                graph = nx.from_sparse6_bytes(encoding)
                source = f"{filename}:{index}"
                assert graph.number_of_nodes() == n, source
                assert graph.number_of_edges() == m, source
                counts = count_by_nonedges(graph, n, source)
                order_counts.update(counts)
                rows.append((n, m, filename, index, *(counts[key] for key in COUNT_KEYS)))
            print("\t".join(map(str, (n, m, expected_graphs, *(order_counts[key] for key in COUNT_KEYS)))))
            totals.update(order_counts)

    output = Path(__file__).with_suffix(".tsv")
    with output.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("n", "m", "sparse6_file", "graph_line", *COUNT_KEYS))
        writer.writerows(rows)
    print("\t".join(map(str, ("all", "-", len(rows), *(totals[key] for key in COUNT_KEYS)))))
    print("All covered nonedges have at least two enumerated paths.")
    print(f"Per-graph TSV = {output}")


if __name__ == "__main__":
    main()
