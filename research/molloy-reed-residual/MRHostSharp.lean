import Mathlib

/-! # The maximum-degree increase for complete graph embeddings -/

namespace MRHost

open SimpleGraph

/-- Embedding a clique of size at least two into a noncomplete host that has no
partition after removing one vertex forces a vertex of degree at least the clique size. -/
theorem maxDegree_ge_clique {q : ℕ} (hq : 2 ≤ q) {V : Type*}
    [Fintype V] [DecidableEq V] (K : SimpleGraph V) [DecidableRel K.Adj]
    (e : completeGraph (Fin q) ↪g K) (ht : K ≠ ⊤)
    (hs : ¬ ∃ (hub : V) (part : V → Bool),
      (∀ ⦃v w⦄, K.Adj v w → v ≠ hub → w ≠ hub → part v = part w) ∧
      (∃ v, v ≠ hub ∧ part v = false) ∧
      (∃ v, v ≠ hub ∧ part v = true)) :
    q ≤ K.maxDegree := by
  classical
  by_contra! hmax
  have no_cross (i : Fin q) (w : V) (hw : w ∉ Set.range e) : ¬ K.Adj (e i) w := by
    let inside := (Finset.univ.erase i).map e.toEmbedding
    have hsub : inside ⊆ K.neighborFinset (e i) := by
      intro u hu
      rcases Finset.mem_map.mp hu with ⟨j, hj, rfl⟩
      apply (K.mem_neighborFinset _ _).mpr
      exact e.map_rel_iff.mpr (Ne.symm (Finset.ne_of_mem_erase hj))
    have hcard : inside.card = q - 1 := by
      simp [inside]
    have heq : inside = K.neighborFinset (e i) := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcard, K.card_neighborFinset_eq_degree]
      exact (K.degree_le_maxDegree (e i)).trans (by omega)
    intro hadj
    have hw' := (K.mem_neighborFinset _ _).mpr hadj
    rw [← heq] at hw'
    rcases Finset.mem_map.mp hw' with ⟨j, _, hj⟩
    exact hw ⟨j, hj⟩
  obtain ⟨z, hz⟩ : ∃ v, v ∉ Set.range e := by
    by_contra! hall
    apply ht
    apply le_antisymm le_top
    intro v w hne
    obtain ⟨i, rfl⟩ := hall v
    obtain ⟨j, rfl⟩ := hall w
    exact e.map_rel_iff.mpr (fun hij => hne (congrArg e hij))
  let i₀ : Fin q := ⟨0, by omega⟩
  let i₁ : Fin q := ⟨1, by omega⟩
  let part (v : V) : Bool := decide (v ∈ Set.range e)
  apply hs
  refine ⟨e i₀, part, ?_, ⟨z, ?_, ?_⟩, ⟨e i₁, ?_, ?_⟩⟩
  · intro v w hadj _ _
    by_cases hv : v ∈ Set.range e <;> by_cases hw : w ∈ Set.range e
    · simp only [part, hv, hw, decide_true]
    · obtain ⟨i, rfl⟩ := hv
      exact (no_cross i w hw hadj).elim
    · obtain ⟨j, rfl⟩ := hw
      exact (no_cross j v hv hadj.symm).elim
    · simp only [part, hv, hw, decide_false]
  · exact fun h => hz ⟨i₀, h.symm⟩
  · simp only [part, hz, decide_false]
  · intro h
    have hh : i₁ = i₀ := e.injective h
    have : (1 : ℕ) = 0 := congrArg Fin.val hh
    omega
  · simp [part]

end MRHost

#print axioms MRHost.maxDegree_ge_clique
