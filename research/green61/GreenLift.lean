import Mathlib

namespace GreenLift

/-- Scaling a cover of the odd squares by successive powers of four covers all the squares. -/
theorem exists_square_cover_of_odd (n : ℕ) (B : Finset ℕ)
    (hB : ∀ i : ℕ, 1 ≤ i → i ≤ n → Odd i → ∃ x ∈ B, ∃ y ∈ B, x + y = i ^ 2) :
    ∃ A : Finset ℕ, A.card ≤ (Nat.log 2 n + 1) * B.card ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ n → ∃ x ∈ A, ∃ y ∈ A, x + y = i ^ 2 := by
  let levels := Finset.range (Nat.log 2 n + 1)
  let dilate (j : ℕ) := B.image fun b => 4 ^ j * b
  refine ⟨levels.biUnion dilate, ?_, ?_⟩
  · simpa only [levels, Finset.card_range] using
      Finset.card_biUnion_le_card_mul levels dilate B.card (fun _ _ => Finset.card_image_le)
  · intro i hi hin
    obtain ⟨j, s, hs, hsplit⟩ := Nat.exists_eq_two_pow_mul_odd (show i ≠ 0 by omega)
    have hspos : 1 ≤ s := by
      obtain ⟨k, hk⟩ := hs
      omega
    have hpowpos : 1 ≤ (2 : ℕ) ^ j := Nat.pow_pos (by decide)
    have hpows : (2 : ℕ) ^ j ≤ i := by
      simpa only [hsplit, mul_one] using Nat.mul_le_mul_left ((2 : ℕ) ^ j) hspos
    have hsi : s ≤ i := by
      simpa only [hsplit, one_mul] using Nat.mul_le_mul_right s hpowpos
    have hj : j ∈ levels :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (hpows.trans hin)))
    obtain ⟨x, hx, y, hy, hxy⟩ := hB s hspos (hsi.trans hin) hs
    have hmem (b : ℕ) (hb : b ∈ B) : 4 ^ j * b ∈ levels.biUnion dilate :=
      Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_image_of_mem _ hb⟩
    refine ⟨4 ^ j * x, hmem x hx, 4 ^ j * y, hmem y hy, ?_⟩
    have hscale : (4 : ℕ) ^ j = ((2 : ℕ) ^ j) ^ 2 := by
      change ((2 : ℕ) ^ 2) ^ j = ((2 : ℕ) ^ j) ^ 2
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 j]
    rw [← Nat.mul_add, hxy, hsplit, mul_pow, hscale]

end GreenLift

#print axioms GreenLift.exists_square_cover_of_odd
