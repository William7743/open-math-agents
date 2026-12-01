"""Exhaustive small graphs for the host construction and explicit product palettes."""

from itertools import combinations, product
from collections import deque


def host(n, edges):
    vertices = list(product(range(n), range(5)))
    adj = {v: set() for v in vertices}

    def add(x, y):
        adj[x].add(y)
        adj[y].add(x)

    for i, j in edges:
        add((i, 0), (j, 0))
    for i in range(n):
        isolated = not adj[(i, 0)]
        for a, b in combinations(range(1, 5), 2):
            add((i, a), (i, b))
        add((i, 0), (i, 1))
        if isolated:
            add((i, 0), (i, 2))
        if i:
            for rail in (3, 4):
                add((i - 1, rail), (i, rail))
    return adj


def check_hosts():
    total = deletions = 0
    for n in range(1, 6):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = {p for k, p in enumerate(possible) if mask & (1 << k)}
            graph = host(n, edges)
            delta = max(sum(i in e for e in edges) for i in range(n))
            assert max(map(len, graph.values())) <= max(delta + 1, 5)
            assert {(i, j) for i, j in possible if (j, 0) in graph[i, 0]} == edges
            assert (0, 3) not in graph[0, 0]
            assert all((0, a) in graph[0, b] for a, b in combinations(range(1, 5), 2))
            for hub in graph:
                start = next(v for v in graph if v != hub)
                seen = {start, hub}
                todo = deque([start])
                while todo:
                    x = todo.popleft()
                    for y in graph[x] - seen:
                        seen.add(y)
                        todo.append(y)
                assert len(seen) == len(graph)
                deletions += 1
            total += 1
    print(f"Host checks: {total} labelled input graphs, {deletions} vertex deletions")


def check_products():
    for m, s in product(range(1, 5), range(1, 6)):
        q = 2 * m + 1
        vertices = list(product(range(q), (0, 1), range(s)))
        vertex_color = {v: (2 * v[0] + v[1]) % q for v in vertices}
        used = {v: {vertex_color[v]} for v in vertices}
        for x, y in combinations(vertices, 2):
            i, side, a = x
            j, other, b = y
            if x[1:] == y[1:]:
                color = (i + j + side) % q
            elif i == j and side != other:
                color = q + (a + b) % s
            else:
                continue
            assert vertex_color[x] != vertex_color[y]
            assert color not in used[x] and color not in used[y]
            used[x].add(color)
            used[y].add(color)
        assert all(len(palette) == q + s for palette in used.values())
    print("Product checks: 20 parameter pairs, every vertex and incident edge colored")


if __name__ == "__main__":
    check_hosts()
    check_products()
