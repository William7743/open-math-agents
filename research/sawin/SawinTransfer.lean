import FormalConjectures.ErdosProblems.«90»

/-! Transfer ordered unit-distance counts in the complex plane to Erdős's maximum. -/

namespace SawinTransfer

open Filter EuclideanGeometry
open scoped Classical EuclideanGeometry

private lemma ordered_card_le (S : Finset ℝ²) :
    ((S ×ˢ S).filter (fun p => dist p.1 p.2 = 1)).card ≤ 2 * unitDistNum S := by
  let E := (S ×ˢ S).filter (fun p => dist p.1 p.2 = 1)
  let f : ℝ² × ℝ² → Sym2 ℝ² := fun p => s(p.1, p.2)
  have hf : ∀ p q, f p = f q → p = q ∨ p = q.swap := by
    intro p q h
    exact Sym2.mk_eq_mk_iff.mp h
  have himage : E.image f ⊆ S.sym2.filter (fun z => dist z.out.1 z.out.2 = 1) := by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hpS, hpdist⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpS
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_sym2_iff]
      intro a ha
      change a ∈ s(p.1, p.2) at ha
      rcases Sym2.mem_iff.mp ha with rfl | rfl
      · exact hp1
      · exact hp2
    · have hout : f (f p).out = f p := (f p).out_eq
      rcases hf _ _ hout with h | h
      · rw [h]; exact hpdist
      · rw [h]; exact (dist_comm _ _).trans hpdist
  have hfibers : ∀ z ∈ E.image f, (E.filter (fun p => f p = z)).card ≤ 2 := by
    intro z hz
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
    have hsub : E.filter (fun q => f q = f p) ⊆ {p, p.swap} := by
      intro q hq
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        hf q p (Finset.mem_filter.mp hq).2
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans (by simp))
  change E.card ≤ 2 * unitDistNum S
  calc
    E.card = ∑ z ∈ E.image f, (E.filter (fun p => f p = z)).card :=
      Finset.card_eq_sum_card_image f E
    _ ≤ ∑ _z ∈ E.image f, 2 := Finset.sum_le_sum hfibers
    _ = 2 * (E.image f).card := by simp [mul_comm]
    _ ≤ 2 * unitDistNum S := Nat.mul_le_mul_left _ (Finset.card_le_card himage)

lemma count_le (U : Finset ℂ) :
    (((U ×ˢ U).filter (fun e => dist e.1 e.2 = 1)).card : ℝ) / 2 ≤
      (Erdos90.maxUnitDistances U.card : ℝ) := by
  let f : ℂ →ₗᵢ[ℝ] ℝ² := Complex.orthonormalBasisOneI.repr.toLinearIsometry
  let S := U.map ⟨f, f.injective⟩
  have hS : S.card = U.card := Finset.card_map _
  have hcard : ((U ×ˢ U).filter (fun e => dist e.1 e.2 = 1)).card ≤
      ((S ×ˢ S).filter (fun e => dist e.1 e.2 = 1)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (f p.1, f p.2)) ?_ ?_
    · intro p hp
      obtain ⟨hpU, hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpU
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_map.mpr ⟨_, h1, rfl⟩, Finset.mem_map.mpr ⟨_, h2, rfl⟩⟩,
        (f.isometry.dist_eq _ _).trans hd⟩
    · intro p _ q _ h
      exact Prod.ext (f.injective (congrArg Prod.fst h)) (f.injective (congrArg Prod.snd h))
  have hmax : unitDistNum S ≤ Erdos90.maxUnitDistances U.card :=
    le_csSup (Erdos90.unitDistanceCounts_BddAbove _) ⟨S, hS, rfl⟩
  have h := hcard.trans ((ordered_card_le S).trans (Nat.mul_le_mul_left 2 hmax))
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact_mod_cast h

/-- Transfer the sequence bound at any exponent at most the normalizing exponent. -/
theorem of_sequence
    (U : ℕ → Finset ℂ) (α β : ℝ) (hαβ : α ≤ β)
    (hc : Tendsto (fun j => (U j).card) atTop atTop)
    (he : Tendsto (fun j =>
      ((((U j) ×ˢ (U j)).filter (fun e => dist e.1 e.2 = 1)).card : ℝ) / 2 /
        ((U j).card : ℝ)^β) atTop atTop) :
    {n : ℕ | (n : ℝ)^α ≤ (Erdos90.maxUnitDistances n : ℝ)}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨j, hj, hr⟩ := ((hc.eventually_gt_atTop N).and (he.eventually_ge_atTop 1)).exists
  refine ⟨(U j).card, ?_, hj⟩
  change N < (U j).card at hj
  have hpos : 0 < ((U j).card : ℝ) := by exact_mod_cast (show 0 < (U j).card by omega)
  have hone : 1 ≤ ((U j).card : ℝ) := by exact_mod_cast (show 1 ≤ (U j).card by omega)
  have h := (le_div_iff₀ (Real.rpow_pos_of_pos hpos β)).mp hr
  rw [one_mul] at h
  exact (Real.rpow_le_rpow_of_exponent_le hone hαβ).trans (h.trans (count_le (U j)))


theorem sawin_of_naslund_sequence
    (h : ∃ U : ℕ → Finset ℂ,
      Tendsto (fun j => (U j).card) atTop atTop ∧
      Tendsto (fun j => ((((U j) ×ˢ (U j)).filter
          (fun e => dist e.1 e.2 = 1)).card : ℝ) / 2 /
          ((U j).card : ℝ) ^ (20863 / 20000 : ℝ)) atTop atTop) :
    type_of% @Erdos90.erdos_90.variants.sawin_explicit := by
  obtain ⟨U,hc,he⟩ := h
  exact of_sequence U _ _ (by norm_num : (1.014114 : ℝ) ≤ 20863/20000) hc he

end SawinTransfer
