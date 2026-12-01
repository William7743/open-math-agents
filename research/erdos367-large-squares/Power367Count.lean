import Mathlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Power367Count

/-- One step of the telescoping bound, keeping the quotients in `ℕ`. -/
private theorem div_sq_step (X d : ℕ) (hd : 0 < d) :
    X / (d + 1)^2 + X / (d + 1) ≤ X / d := by
  rw [Nat.le_div_iff_mul_le hd]
  have hmul : (X / (d + 1)^2) * d ≤ X / (d + 1) := by
    rw [pow_two, ← Nat.div_div_eq_div_mul]
    calc
      _ ≤ (X / (d + 1) / (d + 1)) * (d + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ d)
      _ ≤ _ := Nat.div_mul_le_self _ _
  calc
    _ = X / (d + 1)^2 * d + X / (d + 1) * d := Nat.add_mul ..
    _ ≤ X / (d + 1) + X / (d + 1) * d := Nat.add_le_add_right hmul _
    _ = (X / (d + 1)) * (d + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ X := Nat.div_mul_le_self _ _

private theorem div_sq_tail (X D : ℕ) (hD : 0 < D) (n : ℕ) :
    (∑ k ∈ range n, X / (D + k + 1)^2) + X / (D + n) ≤ X / D := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_assoc]
    exact (Nat.add_le_add_left (div_sq_step X (D + n) (by omega)) _).trans ih

/-- Positive integers at most `X` having a square divisor with root greater than `D`. -/
theorem large_square_count (X D : ℕ) (hD : 0 < D) :
    (@Finset.filter ℕ (fun m => ∃ d : ℕ, D < d ∧ d^2 ∣ m)
      (Classical.decPred _) (Icc 1 X)).card * D ≤ X := by
  classical
  let multiples (k : ℕ) : Finset ℕ :=
    (Icc 1 (X / (D + k + 1)^2)).image fun q => (D + k + 1)^2 * q
  have hsubset :
      (Icc 1 X).filter (fun m => ∃ d : ℕ, D < d ∧ d^2 ∣ m) ⊆
        (range (X - D)).biUnion multiples := by
    intro m hm
    obtain ⟨hm, d, hDd, hdm⟩ := mem_filter.mp hm
    obtain ⟨hmpos, hmX⟩ := mem_Icc.mp hm
    have hdpos : 0 < d := by omega
    have hdX : d ≤ X := calc
      d ≤ d^2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ hdpos
      _ ≤ m := Nat.le_of_dvd hmpos hdm
      _ ≤ X := hmX
    obtain ⟨q, hq⟩ := hdm
    have hqpos : 1 ≤ q := by
      by_contra! hqzero
      have : q = 0 := by omega
      simp [this] at hq
      omega
    have hqX : q ≤ X / d^2 := (Nat.le_div_iff_mul_le (pow_pos hdpos _)).2 <| by
      rw [Nat.mul_comm, ← hq]
      exact hmX
    let k := d - (D + 1)
    have hk : k < X - D := by dsimp [k]; omega
    have hdk : D + k + 1 = d := by dsimp [k]; omega
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image.mpr
      ⟨q, by rw [hdk]; exact mem_Icc.mpr ⟨hqpos, hqX⟩, by rw [hdk, ← hq]⟩⟩
  apply (Nat.le_div_iff_mul_le hD).mp
  calc
    _ ≤ ((range (X - D)).biUnion multiples).card := card_le_card hsubset
    _ ≤ ∑ k ∈ range (X - D), (multiples k).card := card_biUnion_le
    _ ≤ ∑ k ∈ range (X - D), X / (D + k + 1)^2 := by
      apply sum_le_sum
      intro k _
      exact card_image_le.trans (by simp [Nat.card_Icc])
    _ ≤ X / D := (Nat.le_add_right _ _).trans (div_sq_tail X D hD (X - D))

end Power367Count

#print axioms Power367Count.large_square_count
