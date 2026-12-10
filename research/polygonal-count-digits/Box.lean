import FormalConjectures.OEIS.«160324»

/-! Bounds on the finite sums counting the representations in OEIS A160324. -/

namespace OMA.Box

private def weight (n x y z : ℕ) : ℕ :=
  if x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n then 1 else 0

/-- The sum in `OeisA160324.a` with a common parameter for the three ranges. -/
def CountBox (L n : ℕ) : ℕ :=
  ∑ x ∈ Finset.range L, ∑ y ∈ Finset.range L, ∑ z ∈ Finset.range L, weight n x y z

private lemma pred_sq_le_polygonal {k x : ℕ} (hk : 4 ≤ k) :
    (x - 1) ^ 2 ≤ OeisA160324.polygonalNumber k x := by
  cases x with
  | zero => simp [OeisA160324.polygonalNumber]
  | succ j =>
    simp only [OeisA160324.polygonalNumber, Nat.succ_sub_one]
    have hround : (j + 1) * j ≤ 2 * (((j + 1) * j) / 2) + 1 := by omega
    have hexpand : (j + 1) * j = j ^ 2 + j := by ring
    have hscale : 2 * (((j + 1) * j) / 2) ≤ (k - 2) * (((j + 1) * j) / 2) :=
      Nat.mul_le_mul_right _ (by omega)
    change j ^ 2 ≤ (k - 2) * (((j + 1) * j) / 2) + (j + 1)
    omega

/-- Every representation already belongs to the ranges used in `OeisA160324.a`. -/
theorem representation_bounds {x y z n : ℕ}
    (h : x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n) :
    x < n.sqrt + 2 ∧ y < n.sqrt + 2 ∧ z < n.sqrt + 2 := by
  have hx : x ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hy : y - 1 ≤ n.sqrt := Nat.le_sqrt'.mpr
    (le_trans (pred_sq_le_polygonal (k := 5) (by decide)) (show OeisA160324.pentagonal y ≤ n by omega))
  have hz : z - 1 ≤ n.sqrt := Nat.le_sqrt'.mpr
    (le_trans (pred_sq_le_polygonal (k := 6) (by decide)) (show OeisA160324.hexagonal z ≤ n by omega))
  omega

private lemma sum_range_eq_of_support {L B : ℕ} (hBL : B ≤ L) (f : ℕ → ℕ)
    (h : ∀ i, B ≤ i → f i = 0) :
    (∑ i ∈ Finset.range L, f i) = ∑ i ∈ Finset.range B, f i := by
  symm
  apply Finset.sum_subset (Finset.range_mono hBL)
  intro i _ hi
  apply h
  simpa only [Finset.mem_range, not_lt] using hi

theorem countBox_eq_a {L n : ℕ} (h : n.sqrt + 2 ≤ L) :
    CountBox L n = OeisA160324.a n := by
  let B := n.sqrt + 2
  change CountBox L n = CountBox B n
  unfold CountBox
  calc
    _ = ∑ x ∈ Finset.range B, ∑ y ∈ Finset.range L, ∑ z ∈ Finset.range L, weight n x y z := by
      apply sum_range_eq_of_support h
      intro x hx
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.sum_eq_zero
      intro z _
      exact if_neg (fun he => (Nat.not_lt_of_ge hx) (representation_bounds he).1)
    _ = ∑ x ∈ Finset.range B, ∑ y ∈ Finset.range B, ∑ z ∈ Finset.range L, weight n x y z := by
      apply Finset.sum_congr rfl
      intro x _
      apply sum_range_eq_of_support h
      intro y hy
      apply Finset.sum_eq_zero
      intro z _
      exact if_neg (fun he => (Nat.not_lt_of_ge hy) (representation_bounds he).2.1)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply sum_range_eq_of_support h
      intro z hz
      exact if_neg (fun he => (Nat.not_lt_of_ge hz) (representation_bounds he).2.2)

private lemma sum_weight_le_one (L n y z : ℕ) :
    (∑ x ∈ Finset.range L, weight n x y z) ≤ 1 := by
  by_cases h : ∃ x ∈ Finset.range L, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n
  · obtain ⟨x, hx, hrep⟩ := h
    rw [Finset.sum_eq_single x]
    · simp [weight, hrep]
    · intro x' _ hne
      apply if_neg
      intro hrep'
      have hsq : x' ^ 2 = x ^ 2 := by omega
      exact hne (Nat.pow_left_injective (n := 2) (by decide) hsq)
    · exact fun hnot => (hnot hx).elim
  · rw [Finset.sum_eq_zero]
    · decide
    · intro x hx
      exact if_neg (fun hrep => h ⟨x, hx, hrep⟩)

theorem countBox_le (L n : ℕ) : CountBox L n ≤ L ^ 2 := by
  calc
    CountBox L n =
        ∑ y ∈ Finset.range L, ∑ z ∈ Finset.range L, ∑ x ∈ Finset.range L, weight n x y z := by
      rw [CountBox, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ ≤ ∑ _y ∈ Finset.range L, ∑ _z ∈ Finset.range L, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro z _
      exact sum_weight_le_one L n y z
    _ = L ^ 2 := by simp [pow_two]

theorem a_le (n : ℕ) : OeisA160324.a n ≤ (n.sqrt + 2) ^ 2 := by
  rw [← countBox_eq_a (L := n.sqrt + 2) (n := n) le_rfl]
  exact countBox_le _ _

end OMA.Box

#print axioms OMA.Box.representation_bounds
#print axioms OMA.Box.countBox_eq_a
#print axioms OMA.Box.countBox_le
#print axioms OMA.Box.a_le
