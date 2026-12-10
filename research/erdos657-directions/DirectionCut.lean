import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1

/-! Finite partition of an edge family into two large subfamilies with disjoint directions. -/

-- Credit: @William7743

namespace DirectionCut

theorem split_classes {E : Type*} [DecidableEq E] (same : E → E → Prop)
    [DecidableRel same] (heq : Equivalence same) (F : Finset E) (hF : F.Nonempty)
    (n u : ℕ) (hn : 0 < n)
    (h : ∀ e ∈ F, n ≤ u * (F.filter (fun y => ¬ same e y)).card) :
    ∃ L ⊆ F, ∃ R ⊆ F, (∀ x ∈ L, ∀ y ∈ R, ¬ same x y) ∧
      n ≤ (3 * u) * L.card ∧ n ≤ (3 * u) * R.card := by
  let k := 3 * u
  let C (e : E) := F.filter (same e)
  have hC (e : E) : C e ⊆ F := Finset.filter_subset _ _
  have hk : u ≤ k := by dsimp [k]; omega
  by_cases hbig : ∃ e ∈ F, n ≤ k * (C e).card
  · obtain ⟨e, he, hc⟩ := hbig
    refine ⟨C e, hC e, F.filter (fun y => ¬ same e y), Finset.filter_subset _ _, ?_, hc,
      (h e he).trans (Nat.mul_le_mul_right _ hk)⟩
    intro x hx y hy hxy
    exact (Finset.mem_filter.mp hy).2 (heq.trans (Finset.mem_filter.mp hx).2 hxy)
  push Not at hbig
  let closed (L : Finset E) : Prop := ∀ x ∈ L, ∀ y ∈ F, same x y → y ∈ L
  have htotal : n ≤ u * F.card := by
    obtain ⟨e, he⟩ := hF
    exact (h e he).trans (Nat.mul_le_mul_left _ (Finset.card_le_card
      (Finset.filter_subset _ _)))
  have hmin : ∃ m : ℕ, ∃ L : Finset E, L ⊆ F ∧ closed L ∧ n ≤ k * L.card ∧ L.card = m :=
    ⟨F.card, F, fun _ hx => hx, fun _ _ _ hy _ => hy,
      htotal.trans (Nat.mul_le_mul_right _ hk), rfl⟩
  classical
  obtain ⟨L, hLF, hclosed, hlarge, hcard⟩ := Nat.find_spec hmin
  have hL : L.Nonempty := by
    by_contra hempty
    have hzero : L.card = 0 := Finset.card_eq_zero.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hempty)
    simp [hzero] at hlarge
    omega
  obtain ⟨e, he⟩ := hL
  have heF := hLF he
  have hCeL : C e ⊆ L := by
    intro y hy
    exact hclosed e he y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
  have heC : e ∈ C e := Finset.mem_filter.mpr ⟨heF, heq.refl e⟩
  have hremoved : (L \ C e).card < Nat.find hmin := by
    rw [← hcard]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
    intro hEq
    have heRemoved : e ∈ L \ C e := by rw [hEq]; exact he
    exact (Finset.mem_sdiff.mp heRemoved).2 heC
  have hsmall : k * (L \ C e).card < n := by
    by_contra! hnsmall
    apply Nat.find_min hmin hremoved
    refine ⟨L \ C e, Finset.sdiff_subset.trans hLF, ?_, hnsmall, rfl⟩
    intro x hx y hy hxy
    obtain ⟨hxL, hxC⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨hclosed x hxL y hy hxy, ?_⟩
    intro hyC
    exact hxC (Finset.mem_filter.mpr
      ⟨hLF hxL, heq.trans (Finset.mem_filter.mp hyC).2 (heq.symm hxy)⟩)
  have hsplit : (L \ C e).card + (C e).card = L.card :=
    Finset.card_sdiff_add_card_eq_card hCeL
  have hscaled : k * (L \ C e).card + k * (C e).card = k * L.card := by
    rw [← Nat.mul_add, hsplit]
  have hfull : 3 * n ≤ k * F.card := by
    dsimp [k]
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ htotal
  have hrest : k * (F \ L).card + k * L.card = k * F.card := by
    rw [← Nat.mul_add, Finset.card_sdiff_add_card_eq_card hLF]
  refine ⟨L, hLF, F \ L, Finset.sdiff_subset, ?_, hlarge, ?_⟩
  · intro x hx y hy hxy
    exact (Finset.mem_sdiff.mp hy).2 (hclosed x hx y (Finset.mem_sdiff.mp hy).1 hxy)
  · have := hbig e heF
    show n ≤ k * (F \ L).card
    omega

end DirectionCut

open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos657_erdos_657_variants_higher_dim_R1_H2_R1.H1 := by
  intro k F n u
  dsimp only
  intro hF hn hspread
  exact DirectionCut.split_classes _ (DirectionGeometry.displacement_equivalence k)
    F hF n u hn hspread
