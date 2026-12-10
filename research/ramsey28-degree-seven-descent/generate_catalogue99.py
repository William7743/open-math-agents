import gzip
import hashlib
import json
from itertools import combinations
from pathlib import Path


ROOT = Path(__file__).resolve().parent
ARCHIVE_SHA256 = '9a2e9723342872c95327c5bc194f5d22764b87f079047bcffcba359abf5cc7b5'

PREAMBLE = '''import Mathlib.Combinatorics.SimpleGraph.Clique

namespace Catalogue99

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def graph (rows : Array Nat) : SimpleGraph (Fin 28) where
  Adj u v := u ≠ v ∧ rows[min u.val v.val]!.testBit (max u.val v.val) = true
  symm := ⟨fun {u v} h => ⟨h.1.symm,
    by simpa only [min_comm v.val u.val, max_comm v.val u.val] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (rows : Array Nat) : DecidableRel (graph rows).Adj := fun u v =>
  inferInstanceAs (Decidable
    (u ≠ v ∧ rows[min u.val v.val]!.testBit (max u.val v.val) = true))

/- The number of vertices other than v with exactly one common neighbor with v. -/
def h1 (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj] (v : Fin 28) : Nat :=
  (Finset.univ.filter fun u => u ≠ v ∧
    (Finset.univ.filter fun w => G.Adj u w ∧ G.Adj v w).card = 1).card

abbrev root : Fin 28 := 27

def Verified (rows : Array Nat) (other : Fin 28) : Prop :=
  (graph rows).degree root = 7 ∧ (graph rows).degree other = 7 ∧
  h1 (graph rows) other < h1 (graph rows) root

theorem verified_of_counts (rows : Array Nat) (other : Fin 28)
    (hr : (Finset.univ.filter ((graph rows).Adj root)).card = 7)
    (ho : (Finset.univ.filter ((graph rows).Adj other)).card = 7)
    (hlt : h1 (graph rows) other < h1 (graph rows) root) : Verified rows other := by
  have hdeg (v : Fin 28) : (graph rows).degree v =
      (Finset.univ.filter ((graph rows).Adj v)).card := by
    rw [← (graph rows).card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  exact ⟨(hdeg root).trans hr, (hdeg other).trans ho, hlt⟩
'''


def graph6_rows(line):
    assert len(line) == 60 and line[0] == 90 and all(63 <= c <= 126 for c in line[1:])
    bits = ''.join(f'{c - 63:06b}' for c in line[1:])
    assert bits[351:] == '000'
    rows = [0] * 28
    for (u, v), bit in zip(((u, v) for v in range(1, 27) for u in range(v)), bits[:351], strict=True):
        if bit == '1':
            rows[u] |= 1 << v
            rows[v] |= 1 << u
    return rows


def main():
    archive = (ROOT / 'r38_27.g6.gz').read_bytes()
    assert hashlib.sha256(archive).hexdigest() == ARCHIVE_SHA256
    lines = gzip.decompress(archive).splitlines()
    cases = json.loads((ROOT / 'extension_scan.root-certificates.json').read_bytes())
    assert len(lines) == 477142 and len(cases) == 99
    assert len({(case['source_line_1_based'], tuple(case['A'])) for case in cases}) == 99
    parts = [PREAMBLE, f'\n/- Source archive SHA-256: {ARCHIVE_SHA256}. -/\n']
    statements = []
    proofs = []
    for number, case in enumerate(cases, 1):
        source = case['source_line_1_based']
        line = lines[source - 1]
        assert line.decode('ascii') == case['graph6']
        rows = graph6_rows(line)
        chosen = case['A']
        assert len(chosen) == len(set(chosen)) == 7 and all(0 <= v < 27 for v in chosen)
        assert all(not rows[u] & (1 << v) for u, v in combinations(chosen, 2))
        assert all(rows[v].bit_count() <= 6 for v in chosen)
        for v in chosen:
            rows[v] |= 1 << 27
            rows[27] |= 1 << v
        other = case['competitor']
        assert 0 <= other < 27 and rows[other].bit_count() == rows[27].bit_count() == 7

        def score(v):
            return sum((row & rows[v]).bit_count() == 1 for u, row in enumerate(rows) if u != v)

        assert score(other) == case['competitor_score'] < case['root_score'] == score(27)
        label = f'case{number:02d}'
        mask_text = ', '.join(hex(row) for row in rows)
        parts.append(f'\n/- Source line {source}, A = {chosen}, graph6 = {line.decode("ascii")} -/\n'
                     f'def {label}Rows : Array Nat := #[{mask_text}]\n\n'
                     f'theorem {label} : Verified {label}Rows {other} := by\n'
                     '  apply verified_of_counts\n'
                     '  all_goals decide +kernel\n')
        statements.append(f'Verified {label}Rows {other}')
        proofs.append(label)
    parts.append('\ntheorem all_certified :\n  ' + ' ∧\n  '.join(statements)
                 + ' :=\n  ⟨' + ',\n    '.join(proofs) + '⟩\n\n'
                 '#print axioms all_certified\n\nend Catalogue99\n')
    (ROOT / 'Catalogue99.lean').write_text(''.join(parts), encoding='utf-8')


if __name__ == '__main__':
    main()
