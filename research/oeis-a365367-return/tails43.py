"""Independent integer checks of the translated tail counts and a delayed family."""
from pathlib import Path
import json

def survives(n, k):
    for _ in range(k):
        if n % 3 == 0:
            return False
        n = (5*n+1)//3
    return True

blocks = []
for k in range(12):
    for z in (1, 40, 2026, 10**30 + 7):
        count = sum(survives(n,k) for n in range(z,z+3**k))
        assert count == 2**k
        blocks.append(dict(k=k, z=z, survivors=count))
# u_i = (5^i 3^(m-i) - 1)/2 for i <= m. Choose the center of this finite run.
# For every i < m the odd center is exactly 5^i 3^(m-i-1).
checks = 0
for m in range(4, 101):
    n = (3**m-1)//2
    assert n%81 == 40
    u, poly = n, n
    for i in range(m):
        w = 5**i*3**(m-i-1)
        assert u%3 == 1 and 2*u+1 == 3*w
        assert poly == 3**i*u
        assert (2*poly+3**i) % 3**m == 0
        assert (2*poly+3**i) % 3**(m+1) != 0
        u, poly = (5*u+1)//3, 5*poly+3**i
        checks += 1
    assert u == (5**m-1)//2
report=dict(blocks=blocks, family='(3^m-1)/2', m_inclusive=[4,100], prefix_checks=checks)
Path(__file__).with_suffix('.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
print(len(blocks), checks)
