import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Prod.Lex

/-! Computable rankings by indegree, with vertex index as the tie breaker. -/

namespace PTASDegree

open Prod.Lex

variable {n : ℕ} (adj : Fin n → Fin n → Bool)

/-- The number of incoming edges at a vertex. -/
def inDegree (v : Fin n) : ℕ :=
  (Finset.univ.filter fun x => adj x v = true).card

private def key : Fin n ↪ (ℕ ×ₗ Fin n) where
  toFun v := toLex (inDegree adj v, v)
  inj' := fun _ _ h => congrArg (fun x : ℕ ×ₗ Fin n => (ofLex x).2) h

private def keys : Finset (ℕ ×ₗ Fin n) :=
  Finset.univ.map (key adj)

private theorem card_keys : (keys adj).card = n := by
  simp [keys]

private def keyEquiv : Fin n ≃ ↥(keys adj) where
  toFun v := ⟨key adj v, Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
  invFun k := (ofLex k.val).2
  left_inv _ := rfl
  right_inv k := by
    obtain ⟨v, _, hv⟩ := Finset.mem_map.mp k.property
    apply Subtype.ext
    change key adj (ofLex k.val).2 = k.val
    rw [← hv]
    rfl

/-- The permutation maps each vertex to its zero-based rank by indegree and vertex index. -/
def π_deg : Equiv.Perm (Fin n) :=
  (keyEquiv adj).trans ((keys adj).orderIsoOfFin (card_keys adj)).symm.toEquiv

/-- The permutation ranks vertices lexicographically by indegree and vertex index. -/
theorem π_deg_lt_iff {u v : Fin n} :
    π_deg adj u < π_deg adj v ↔
      inDegree adj u < inDegree adj v ∨ inDegree adj u = inDegree adj v ∧ u < v := by
  change ((keys adj).orderIsoOfFin (card_keys adj)).symm (keyEquiv adj u) <
    ((keys adj).orderIsoOfFin (card_keys adj)).symm (keyEquiv adj v) ↔ _
  rw [OrderIso.lt_iff_lt]
  exact Prod.Lex.toLex_lt_toLex

/-- Earlier vertices in the ranking have weakly smaller indegree. -/
theorem inDegree_le_of_rank_lt {u v : Fin n} (h : π_deg adj u < π_deg adj v) :
    (Finset.univ.filter fun x => adj x u = true).card ≤
      (Finset.univ.filter fun x => adj x v = true).card := by
  rcases (π_deg_lt_iff adj).mp h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

end PTASDegree

