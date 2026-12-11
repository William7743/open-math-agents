"""Recreate the three Hadamard matrices and check every column inner product."""
from pathlib import Path
from itertools import combinations
import json

base = Path(__file__).resolve().parent
data = json.loads((base / 'pairs.json').read_bytes())
assert set(data) == {'77', '85', '93'}
for key, pair in data.items():
    n = int(key)
    a, b = pair['a'], pair['b']
    m = 2 * (n + 1)
    for x in (a, b):
        assert len(x) == n and sum(x) == 1 and set(x) == {-1, 1}
    for k in range(1, n):
        assert sum(x[i] * x[(i+k) % n] for x in (a, b) for i in range(n)) == -2
    mask_a, mask_b = (sum(1 << i for i, s in enumerate(x) if s == 1) for x in (a, b))
    cols = [[-1] + [1]*n + [-1] + [1]*n]
    for j in range(n):
        cols.append([1] + [a[(i+j) % n] for i in range(n)] +
                    [1] + [b[(i+j) % n] for i in range(n)])
    cols.append([-1] + [1]*n + [1] + [-1]*n)
    for j in range(n):
        cols.append([1] + [b[(j-i) % n] for i in range(n)] +
                    [-1] + [-a[(j-i) % n] for i in range(n)])
    assert len(cols) == m
    assert all(len(c) == m and sum(x*x for x in c) == m for c in cols)
    assert all(sum(x*y for x, y in zip(c, d)) == 0 for c, d in combinations(cols, 2))
    rows = [''.join('+' if s == 1 else '-' for s in row) for row in zip(*cols)]
    (base / f'H{m}.txt').write_bytes(('\n'.join(rows)+'\n').encode())
    print(n, mask_a, mask_b, m, m*(m-1)//2, 'orthogonal column pairs')

