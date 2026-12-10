import OMAStatements.S_oeis_a000330

/-!
# Four generalized square pyramidal numbers

Every integer is a sum of four generalized square pyramidal numbers, using explicit
affine indices on the odd integers and on the two even residue classes modulo four.
-/

namespace PyramidFour

open OMA.S_oeis_a000330

local notation "P" => generalizedPolygonalPyramidal 4

/-- The integer quotient at four sides has the usual cubic numerator. -/
theorem six_mul (n : ℤ) : 6 * P n = n * (n + 1) * (2 * n + 1) := by
  have hd : (6 : ℤ) ∣ n * (n + 1) * (2 * n + 1) := by
    rw [Int.dvd_iff_emod_eq_zero]
    rw [Int.mul_emod (n * (n + 1)), Int.mul_emod n, Int.add_emod n 1,
      Int.add_emod (2 * n) 1, Int.mul_emod 2 n]
    have h0 : 0 ≤ n % 6 := Int.emod_nonneg _ (by decide)
    have h6 : n % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
    interval_cases n % 6 <;> norm_num
  change 6 * (n * (n + 1) * ((4 - 2) * n - (4 - 5)) / 6) = _
  have h : (4 - 2 : ℤ) * n - (4 - 5) = 2 * n + 1 := by ring
  rw [h, mul_comm, Int.ediv_mul_cancel hd]

private theorem positive_square (a : ℤ) : P a + P (-a) = a ^ 2 := by
  have h : 6 * (P a + P (-a) - a ^ 2) = 0 := by
    linear_combination six_mul a + six_mul (-a)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by decide))

private theorem negative_square (b : ℤ) : P (-b - 1) + P (b - 1) = -(b ^ 2) := by
  have h : 6 * (P (-b - 1) + P (b - 1) + b ^ 2) = 0 := by
    linear_combination six_mul (-b - 1) + six_mul (b - 1)
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left (by decide))

private theorem other_pair (x : ℤ) : P (x + 1) + P (2 - x) = (2 * x - 1) ^ 2 + 5 := by
  have h : 6 * (P (x + 1) + P (2 - x) - ((2 * x - 1) ^ 2 + 5)) = 0 := by
    linear_combination six_mul (x + 1) + six_mul (2 - x)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by decide))

/-- Every integer admits a four-term representation with absolute indices at most
`|z| + 3`. -/
theorem exists_four_bounded (z : ℤ) :
    ∃ a b c d : ℤ, z = P a + P b + P c + P d ∧
      |a| ≤ |z| + 3 ∧ |b| ≤ |z| + 3 ∧ |c| ≤ |z| + 3 ∧ |d| ≤ |z| + 3 := by
  have hz := le_abs_self z
  have hnz := neg_le_abs z
  by_cases hOdd : z % 2 = 1
  · let x := z / 2
    have hx : z = 2 * x + 1 := by dsimp [x]; omega
    refine ⟨x + 1, -(x + 1), -x - 1, x - 1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [add_assoc (P (x + 1) + P (-(x + 1))), positive_square, negative_square, hx]
      ring
    all_goals (rw [abs_le]; omega)
  by_cases hFour : z % 4 = 0
  · let x := z / 4
    have hx : z = 4 * x := by dsimp [x]; omega
    refine ⟨x + 1, -(x + 1), -(x - 1) - 1, (x - 1) - 1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [add_assoc (P (x + 1) + P (-(x + 1))), positive_square, negative_square, hx]
      ring
    all_goals (rw [abs_le]; omega)
  · let x := z / 4
    have hx : z = 4 * x + 2 := by dsimp [x]; omega
    refine ⟨x + 1, 2 - x, -(2 * x - 2) - 1, (2 * x - 2) - 1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [add_assoc (P (x + 1) + P (2 - x)), other_pair, negative_square, hx]
      ring
    all_goals (rw [abs_le]; omega)

/-- Every integer is a sum of four generalized square pyramidal numbers. -/
theorem exists_four (z : ℤ) : ∃ a b c d : ℤ, z = P a + P b + P c + P d := by
  obtain ⟨a, b, c, d, h, _, _, _, _⟩ := exists_four_bounded z
  exact ⟨a, b, c, d, h⟩

end PyramidFour

#print axioms PyramidFour.six_mul
#print axioms PyramidFour.exists_four_bounded
#print axioms PyramidFour.exists_four
