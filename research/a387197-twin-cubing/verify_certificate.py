"""Cross-check the integers from the Lean certificate by direct modular powering."""
from pathlib import Path
import json
import re
try:
    from gmpy2 import powmod
except ImportError:
    powmod = pow

root = Path(__file__).resolve().parent
source = root / 'FinalReduction.lean'
if not source.exists():
    source = root.parent.parent / 'reductions/oeis-a387197.R1.H2.R2.lean'
text = source.read_text(encoding='utf8')
def entries(after):
    raw = text.split(after, 1)[1].split('] : List ℕ', 1)[0]
    return [int(t) for t in re.findall(r'\d+', raw)]
table = entries('let D := ([')
exceptions = entries('theorem orbit_table : ∀ k ∈ ([')
if not __debug__:
    raise RuntimeError('Enable assertions')
assert len(table) == 1001 and len(set(exceptions)) == len(exceptions)
assert exceptions == entries('k % 60 = 0 ∨ k ∈ ([')
proofs = {}
for i, d in enumerate(table):
    k = 12*i
    if k % 60 == 0:
        assert d == 0
        continue
    N = 32 * 3**k
    if d:
        assert 1 < d < N-1 and (N-1) % d * ((N+1) % d) == 0
        proofs[k] = {'factor': d, 'side': -1 if (N-1) % d == 0 else 1}
    else:
        assert k in exceptions
        # Test each prime modulus separately. This does not iterate cubing.
        a = powmod(3, N//2, N-1) != 3
        b = powmod(3, N//2, N+1) != 1
        assert a or b
        proofs[k] = {'lower_fails': bool(a), 'upper_fails': bool(b)}
assert sorted(proofs) == [k for k in range(12,12001,12) if k%60]
assert [k for k,v in proofs.items() if 'factor' not in v] == exceptions
print(len(proofs), 'cases,', sum('factor' in v for v in proofs.values()),
      'proper factors,', len(exceptions), 'Euler obstructions')
(root / 'checked.json').write_bytes((json.dumps(proofs, indent=2)+'\n').encode())

