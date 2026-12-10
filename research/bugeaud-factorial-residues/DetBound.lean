import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace BlockGap

noncomputable def roundExp (n : ℕ) : ℤ := round (Real.exp n)

noncomputable def expError (n : ℕ) : ℝ := |Real.exp n - (roundExp n : ℝ)|

noncomputable def hankelTwo (n : ℕ) : ℤ :=
  roundExp n * roundExp (n + 2) - roundExp (n + 1) ^ 2

noncomputable def gapConstant : ℝ := (10 * (1 + Real.exp 1) ^ 2)⁻¹

theorem gapConstant_pos : 0 < gapConstant := by
  unfold gapConstant
  positivity

private theorem abs_sub_bound (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le a (-b))

/-- Any upper bound of at most one on the three rounding errors is at least
a fixed multiple of `exp (-n)` when the integer Hankel determinant is nonzero. -/
theorem gap_le_of_hankelTwo_ne_zero {n : ℕ} {b : ℝ} (hD : hankelTwo n ≠ 0)
    (hb : b ≤ 1) (h₀ : expError n ≤ b) (h₁ : expError (n + 1) ≤ b)
    (h₂ : expError (n + 2) ≤ b) :
    gapConstant * Real.exp (-(n : ℝ)) ≤ b := by
  let x : ℝ := Real.exp n
  let t : ℝ := Real.exp 1
  let u : ℝ := Real.exp n - (roundExp n : ℝ)
  let v : ℝ := Real.exp (n + 1 : ℕ) - (roundExp (n + 1) : ℝ)
  let w : ℝ := Real.exp (n + 2 : ℕ) - (roundExp (n + 2) : ℝ)
  have hu : |u| ≤ b := h₀
  have hv : |v| ≤ b := h₁
  have hw : |w| ≤ b := h₂
  have hb₀ : 0 ≤ b := (abs_nonneg u).trans hu
  have hx : 1 ≤ x := by
    change 1 ≤ Real.exp (n : ℝ)
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (Nat.cast_nonneg n)
  have ht : 0 ≤ t := (Real.exp_pos _).le
  have hxt : Real.exp (n + 1 : ℕ) = x * t := by
    rw [Nat.cast_add, Nat.cast_one, Real.exp_add]
  have hxtt : Real.exp (n + 2 : ℕ) = x * t ^ 2 := by
    have htwo : Real.exp (2 : ℝ) = t ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, pow_two]
    rw [Nat.cast_add, Nat.cast_ofNat, Real.exp_add, htwo]
  have hexpand : (hankelTwo n : ℝ) =
      (-x * w - x * t ^ 2 * u + 2 * x * t * v) + (u * w - v * v) := by
    simp only [hankelTwo, Int.cast_sub, Int.cast_mul, Int.cast_pow]
    dsimp only [x, u, v, w]
    rw [hxt, hxtt]
    change _ = (-x * (x * t ^ 2 - _) - x * t ^ 2 * (x - _) +
      2 * x * t * (x * t - _)) + ((x - _) * (x * t ^ 2 - _) - (x * t - _) * (x * t - _))
    ring
  have ha : |-x * w| ≤ x * b := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x)]
    exact mul_le_mul_of_nonneg_left hw (by linarith)
  have hc : |x * t ^ 2 * u| ≤ x * t ^ 2 * b := by
    have hp : 0 ≤ x * t ^ 2 := by positivity
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hu hp
  have hd : |2 * x * t * v| ≤ 2 * x * t * b := by
    have hp : 0 ≤ 2 * x * t := by positivity
    rw [abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hv hp
  have he : |u * w| ≤ b * b := by
    rw [abs_mul]
    exact mul_le_mul hu hw (abs_nonneg _) hb₀
  have hf : |v * v| ≤ b * b := by
    rw [abs_mul]
    exact mul_le_mul hv hv (abs_nonneg _) hb₀
  have hlinear : |-x * w - x * t ^ 2 * u + 2 * x * t * v| ≤
      x * b + x * t ^ 2 * b + 2 * x * t * b := by
    exact (abs_add_le ..).trans (add_le_add ((abs_sub_bound ..).trans (add_le_add ha hc)) hd)
  have hquadratic : |u * w - v * v| ≤ b * b + b * b :=
    (abs_sub_bound ..).trans (add_le_add he hf)
  have hbound : |(hankelTwo n : ℝ)| ≤ (10 * (1 + t) ^ 2) * x * b := by
    rw [hexpand]
    refine (abs_add_le ..).trans ((add_le_add hlinear hquadratic).trans ?_)
    have hb_sq : b * b ≤ b := by simpa using mul_le_mul_of_nonneg_right hb hb₀
    have hb_x : b ≤ x * b := by simpa using mul_le_mul_of_nonneg_right hx hb₀
    have hxt₀ : 0 ≤ x * t * b := by positivity
    have hxt₂ : 0 ≤ x * t ^ 2 * b := by positivity
    nlinarith only [hb_sq, hb_x, hxt₀, hxt₂, show 0 ≤ b from hb₀]
  have hD_int : (1 : ℤ) ≤ |hankelTwo n| := by
    have hp := abs_pos.mpr hD
    omega
  have hD_real : (1 : ℝ) ≤ |(hankelTwo n : ℝ)| := by exact_mod_cast hD_int
  have hcoef : 0 < (10 * (1 + t) ^ 2) * x := by
    have : 0 < x := by linarith
    positivity
  have hdiv : 1 / ((10 * (1 + t) ^ 2) * x) ≤ b :=
    (div_le_iff₀ hcoef).mpr (by simpa only [mul_comm] using hD_real.trans hbound)
  rw [one_div, mul_inv_rev, show x⁻¹ = Real.exp (-(n : ℝ)) from (Real.exp_neg _).symm] at hdiv
  simpa only [gapConstant, mul_comm] using hdiv

private theorem expError_le_one (n : ℕ) : expError n ≤ 1 :=
  (abs_sub_round _).trans (by norm_num)

/-- A nonzero determinant forces at least one of the three rounding errors
to be at least `gapConstant * exp (-n)`. -/
theorem exists_expError_ge_of_hankelTwo_ne_zero {n : ℕ}
    (hD : hankelTwo n ≠ 0) :
    ∃ j ∈ Finset.Icc n (n + 2), gapConstant * Real.exp (-(n : ℝ)) ≤ expError j := by
  let b := max (expError n) (max (expError (n + 1)) (expError (n + 2)))
  have h : gapConstant * Real.exp (-(n : ℝ)) ≤ b :=
    gap_le_of_hankelTwo_ne_zero hD
      (max_le (expError_le_one _) (max_le (expError_le_one _) (expError_le_one _)))
      (le_max_left ..) ((le_max_left ..).trans (le_max_right ..))
      ((le_max_right ..).trans (le_max_right ..))
  rcases le_max_iff.mp h with h₀ | h₁₂
  · exact ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, h₀⟩
  rcases le_max_iff.mp h₁₂ with h₁ | h₂
  · exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h₁⟩
  · exact ⟨n + 2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, h₂⟩

end BlockGap
