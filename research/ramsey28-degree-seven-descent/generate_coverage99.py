import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
PREAMBLE = '''import Catalogue99Bridge
import RootScore

namespace Coverage99

open Catalogue99 SimpleGraph

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Each entry gives the augmented graph's adjacency rows and a certified vertex.
    Every entry has root `Catalogue99.root`, with label 27. -/
def rootedRows : List (Array Nat × Fin 28) :=
'''

ENTRY_CHECK = '''private def verifiedEntries : List (Array Nat × Fin 28) → Prop
  | [] => True
  | (rows, other) :: entries => Verified rows other ∧ verifiedEntries entries

private theorem verified_of_mem {entries : List (Array Nat × Fin 28)}
    (all : verifiedEntries entries) {rows : Array Nat} {other : Fin 28}
    (mem : (rows, other) ∈ entries) : Verified rows other := by
  induction entries with
  | nil => simp at mem
  | cons first entries ih =>
    obtain ⟨a, b⟩ := first
    change Verified a b ∧ verifiedEntries entries at all
    rcases List.mem_cons.mp mem with eq | tail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact all.1
    · exact ih all.2 tail
'''

THEOREMS = '''
/-- The rooted graph `(J, v)` is represented by some entry in the explicit table. -/
def Covered {V : Type*} (J : SimpleGraph V) (v : V) : Prop :=
  ∃ rows other, (rows, other) ∈ rootedRows ∧
    ∃ e : J ≃g graph rows, e v = root

/-- A covered graph has a degree-seven vertex with score strictly below the root's. -/
theorem lower_score_of_covered {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) [DecidableRel J.Adj] (v : V) (covered : Covered J v) :
    J.degree v = 7 ∧ ∃ w, J.degree w = 7 ∧ RootScore.score J w < RootScore.score J v := by
  obtain ⟨rows, other, mem, e, hv⟩ := covered
  obtain ⟨rootDegree, otherDegree, scoreLt⟩ :=
    verified_score (verified_of_mem all_verified mem)
  have rootPreimage : e.symm root = v := by rw [← hv, e.symm_apply_apply]
  refine ⟨?_, e.symm other, ?_, ?_⟩
  · rw [← rootPreimage, ← RootScore.degree_iso e.symm root]
    exact rootDegree
  · rw [← RootScore.degree_iso e.symm other]
    exact otherDegree
  · rw [← rootPreimage, ← RootScore.score_iso e.symm root, ← RootScore.score_iso e.symm other]
    exact scoreLt

#print axioms lower_score_of_covered

end Coverage99
'''


def main():
    certificates = json.loads((ROOT / 'extension_scan.root-certificates.json').read_bytes())
    catalogue = (ROOT / 'Catalogue99.lean').read_text(encoding='utf-8')
    assert len(certificates) == 99
    entries = []
    proofs = []
    for index, cert in enumerate(certificates, 1):
        case = f'case{index:02d}'
        other = cert['competitor']
        assert f'theorem {case} : Verified {case}Rows {other} := by\n' in catalogue
        entries.append(f'({case}Rows, {other})')
        proofs.append(case)
    listing = '  [' + ',\n   '.join(entries) + ']\n\n'
    all_verified = ('\nprivate theorem all_verified : verifiedEntries rootedRows :=\n'
                    '  ⟨' + ',\n    '.join([*proofs, 'True.intro']) + '⟩\n')
    (ROOT / 'Coverage99.lean').write_text(
        PREAMBLE + listing + ENTRY_CHECK + all_verified + THEOREMS, encoding='utf-8')


if __name__ == '__main__':
    main()
