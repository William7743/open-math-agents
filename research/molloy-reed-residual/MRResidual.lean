import MRHostCut
import MRHostDegree
import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R3
import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R2

/-! # The residual Molloy–Reed condition implies the unrestricted bound -/

namespace MRResidual

open SimpleGraph
open OMA.R_TotalColoringConjecture_total_coloring_conjecture_variants_molloy_reed_R3

/-- The property of a specific constant in the registered residual step. -/
def CoreAt (C : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ G.Colorable 3 → G ≠ ⊤ →
    (¬ ∃ (hub : V) (part : V → Bool),
      (∀ ⦃v w⦄, G.Adj v w → v ≠ hub → w ≠ hub → part v = part w) ∧
      (∃ v, v ≠ hub ∧ part v = false) ∧ (∃ v, v ≠ hub ∧ part v = true)) →
    G.TotalColorable (G.maxDegree + C)

/-- The restricted bound applies to every graph, with overhead one for maximum degree at least four. -/
theorem transfer {C : ℕ} (core : CoreAt C) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.totalChromaticNumber ≤ max (G.maxDegree + 1) 5 + C := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    have : IsEmpty V := h
    exact G.totalChromaticNumber_le_card_add_card.trans (by simp)
  | inr h =>
    let e := Fintype.equivFin V
    let F := G.map e
    let eqv : G ≃g F := SimpleGraph.Iso.map e G
    let K := MRHost.graph F
    let i := e (Classical.choice h)
    have hK := core K (MRHost.not_three_colorable F i) (MRHost.not_top F i) (MRHost.no_split F)
    obtain ⟨c,hc⟩ := hK
    let emb := eqv.toEmbedding.trans (MRHost.embed F)
    have hh : G.TotalColorable (K.maxDegree + C) :=
      ⟨_, MolloyReedTransfer.pullback_isTotalColoring emb hc⟩
    apply (Nat.sInf_le hh).trans
    rw [eqv.maxDegree_eq]
    exact Nat.add_le_add_right (MRHost.maxDegree_bound F) C

/-- The third hypothesis of R3 is equivalent on its own to the original theorem. -/
theorem equivalent :
    H3 ↔ type_of% @TotalColoringConjecture.total_coloring_conjecture.variants.molloy_reed := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C+5, ?_⟩
    intro V _ _ G _
    exact (transfer (C := C) hC G).trans (by omega)
  · rintro ⟨C,hC⟩
    refine ⟨C, ?_⟩
    intro V _ _ G _ _ _ _
    exact increase_colors (hC G)
      (Nat.sInf_mem (s := {k : ℕ | G.TotalColorable k}) ⟨_, G.totalColorable_card_add_card⟩)

end MRResidual

#print axioms MRResidual.transfer
#print axioms MRResidual.equivalent
