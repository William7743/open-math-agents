"""Finite checks of the one-vertex extension in characteristic two. Python 3."""
from itertools import combinations, product
from math import comb
from pathlib import Path
import json


def mul(a, b, q, poly):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        if a & q:
            a ^= poly
        b >>= 1
    return c


def squares(g):
    return sum(comb(len(a & b), 2) for a, b in combinations(g, 2)) // 2


def check(q, poly):
    F = range(q)
    table = [[mul(a, b, q, poly) for b in F] for a in F]
    assert all(len(set(row)) == q for row in table[1:])
    pts = [(1, x, y) for x, y in product(F, repeat=2)]
    pts += [(0, 1, x) for x in F] + [(0, 0, 1)]
    g = [set() for _ in pts]
    for i, j in combinations(range(len(g)), 2):
        a, b, c = pts[i]
        x, y, z = pts[j]
        if table[a][x] ^ table[b][y] ^ table[c][z] == 0:
            g[i].add(j)
            g[j].add(i)
    E = q * (q + 1)**2 // 2
    assert len(g) == q*q + q + 1 and sum(map(len, g)) == 2 * E and squares(g) == 0
    u = pts.index((1, 1, 0))
    assert len(g[u]) == q and all(not g[x] & g[u] for x in g[u])
    entries = []
    for r in range(q+1):
        S = {u, *sorted(g[u])[:r]}
        new = [ns | {len(g)} if i in S else ns.copy() for i, ns in enumerate(g)] + [S]
        e, count = sum(map(len, new)) // 2, squares(new)
        assert e == E+r+1 and count == comb(r, 2)
        entries.append([r, e, count])
    return dict(q=q, polynomial=poly, vertices=len(g)+1, base_edges=E, cases=entries)


if __name__ == "__main__":
    results = [check(q, poly) for q, poly in [(2,3), (4,7), (8,11), (16,19), (32,37)]]
    print([(d["vertices"], d["cases"][2]) for d in results])
    Path(__file__).with_suffix(".json").write_text(json.dumps(results, indent=2) + "\n")

