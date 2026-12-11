"""Read-only verification of all templates and sample colorings. Python 3.12."""
from pathlib import Path
from itertools import combinations, combinations_with_replacement
import json
if not __debug__:
    raise RuntimeError('Enable assertions')
folder = Path(__file__).resolve().parent
V = set(range(13))
pairs = {frozenset(e) for e in combinations(V, 2)}
templates = json.loads((folder/'templates39.json').read_bytes())
expected = {(a, b, c, u) for a,b,c in combinations_with_replacement(range(3,14), 3)
            for u in (0,1) if a+b+c+u <= 16}
assert len(templates) == len(expected) == 54
assert {tuple(r[:4]) for r in templates} == expected


def verify(blocks, colors, perm):
    assert set(perm) == V and len(perm) == 13
    assert len(blocks) == len(colors)
    assert all(B <= V and len(B) >= 3 for B in blocks)
    assert all(len(B & C) <= 1 for B,C in combinations(blocks, 2))
    rest = pairs - {frozenset(e) for B in blocks for e in combinations(B, 2)}
    full = list(zip(blocks, colors)) + [(e, sum(perm[x] for x in e)%13) for e in rest]
    assert len(full) == len(blocks) + len(rest)
    assert all(c in V for _,c in full)
    assert all(not (A & B) or i != j for (A,i),(B,j) in combinations(full, 2))
    return len(rest)


for a,b,c,u,w in templates:
    blocks = A,B,C = list(map(set, w[:3]))
    assert [len(X) for X in blocks] == [a,b,c]
    assert len(A&B&C) == u
    assert all(len(X & Y) == 1 for X,Y in combinations(blocks, 2))
    for B0,t in zip(blocks,w[3:]):
        assert {(t-v)%13 for v in B0} == B0
    verify(blocks,w[3:],range(13))
print('Templates:', len(expected), 'including', sum(r[-1] for r in expected), 'concurrent')
records = json.loads((folder/'palette_sample.json').read_bytes())['cases']
for row in records:
    assert row['status'] == 'found'
    assert verify(list(map(set,row['blocks'])),row['colors'],row['permutation']) == row['binary_count']
singles = json.loads((folder/'singleton39.json').read_bytes())
assert {r['name'] for r in singles} == {r['name'] for r in records if len(r['blocks']) <= 13}
for row in singles:
    assert len(set(row['colors'])) == len(row['blocks'])
    assert row['blocks'] == next(r['blocks'] for r in records if r['name']==row['name'])
    verify(list(map(set,row['blocks'])),row['colors'],row['permutation'])
print('General samples:', len(records), 'with a second distinct-color test:', len(singles))

