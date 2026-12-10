import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Data.Fintype.EquivFin

namespace OMA.R_arxiv_2309_16252_R1_H1_R2

/-- At any single stage, a generating tuple for a perfect group lifts to a
tuple of words in the commutator subgroup of its free group. -/
theorem single_stage_words {H : Type*} [Group H] {d : ℕ}
    (perfect : commutator H = ⊤)
    (gen : ∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) :
    ∃ (f : FreeGroup (Fin d) →* H) (w : Fin d → commutator (FreeGroup (Fin d))),
      Function.Surjective f ∧ ∀ i, f (FreeGroup.of i) = f (w i).val := by
  classical
  obtain ⟨s, hcard, hgen⟩ := gen
  let e := s.equivFin
  let tuple (i : Fin d) : H :=
    if hi : i.val < s.card then (e.symm ⟨i.val, hi⟩).val else 1
  have subset_range : (s : Set H) ⊆ Set.range tuple := by
    intro x hx
    let a : s := ⟨x, hx⟩
    refine ⟨Fin.castLE hcard (e a), ?_⟩
    change (if hi : (e a).val < s.card then (e.symm ⟨(e a).val, hi⟩).val else 1) = x
    simp [a]
  let f := FreeGroup.lift tuple
  have surj : Function.Surjective f := by
    apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
    apply eq_top_iff.mpr
    rw [← hgen]
    exact Subgroup.closure_mono subset_range
  have map_top : (commutator (FreeGroup (Fin d))).map f = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr surj, ← commutator_def, perfect]
  have lift_word (i : Fin d) :
      ∃ w : commutator (FreeGroup (Fin d)), f (FreeGroup.of i) = f w.val := by
    have h : f (FreeGroup.of i) ∈ (commutator (FreeGroup (Fin d))).map f := by
      rw [map_top]
      exact Subgroup.mem_top _
    obtain ⟨w, hcomm, hw⟩ := Subgroup.mem_map.mp h
    exact ⟨⟨w, hcomm⟩, hw.symm⟩
  choose words hwords using lift_word
  exact ⟨f, words, surj, hwords⟩

#print axioms single_stage_words

end OMA.R_arxiv_2309_16252_R1_H1_R2
