import Catalogue99
import RootScore

namespace Catalogue99

private theorem card_subtype_eq_filter (p : Fin 28 → Prop) [DecidablePred p] :
    Nat.card {v // p v} = (Finset.univ.filter p).card := by
  let s : Finset (Fin 28) := Finset.univ.filter p
  have e : {v // p v} ≃ ↥s :=
    (Equiv.refl (Fin 28)).subtypeEquiv (fun v => by simp [s])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem score_eq_h1 (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj] (v : Fin 28) :
    RootScore.score G v = h1 G v := by
  classical
  have hcommon (u : Fin 28) : Nat.card (G.commonNeighbors v u) =
      (Finset.univ.filter fun w => G.Adj u w ∧ G.Adj v w).card := by
    have e : G.commonNeighbors v u ≃ {w : Fin 28 // G.Adj u w ∧ G.Adj v w} :=
      (Equiv.refl (Fin 28)).subtypeEquiv (fun w => by
        simp only [Equiv.refl_apply, SimpleGraph.mem_commonNeighbors, and_comm])
    exact (Nat.card_congr e).trans (card_subtype_eq_filter _)
  unfold RootScore.score h1
  rw [card_subtype_eq_filter]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcommon]

theorem verified_score {rows : Array Nat} {other : Fin 28} (h : Verified rows other) :
    (graph rows).degree root = 7 ∧ (graph rows).degree other = 7 ∧
      RootScore.score (graph rows) other < RootScore.score (graph rows) root := by
  unfold Verified at h
  rw [score_eq_h1, score_eq_h1]
  exact h

#print axioms verified_score

end Catalogue99
