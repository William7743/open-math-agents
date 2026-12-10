import Geometric
import DenGrowth
import DetBound
import Mathlib.Analysis.Complex.ExponentialBounds
import OMAReductions.R_Bugeaud01_problem_10_2_R1

/-!
# Short intervals of rounded exponential values

Every sufficiently late interval from `n` through `n + n / L` contains a
nonzero two-by-two Hankel determinant and an exponential rounding error
bounded below in terms of the right endpoint.
-/

open Filter

namespace BlockGap

private theorem two_mul_exp_lt_eight_pow {n : ℕ} (hn : 0 < n) :
    2 * Real.exp n < (8 : ℝ) ^ n := by
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul, mul_one]
  have he : Real.exp 1 < 4 := Real.exp_one_lt_three.trans (by norm_num)
  have hp : Real.exp (n : ℝ) < (4 : ℝ) ^ n := by
    rw [hexp]
    exact pow_lt_pow_left₀ he (Real.exp_pos _).le hn.ne'
  calc
    2 * Real.exp n < 2 * (4 : ℝ) ^ n := mul_lt_mul_of_pos_left hp (by norm_num)
    _ ≤ (2 : ℝ) ^ n * (4 : ℝ) ^ n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [pow_one] using
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn : (2 : ℝ) ^ 1 ≤ 2 ^ n)
    _ = (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num

/-- Eventually every interval from `n` through `n + n / L` contains all three
entries of a nonzero Hankel determinant of rounded exponential values. -/
theorem eventually_exists_hankelTwo_ne_zero_in_short_interval (L : ℕ) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, n ≤ k ∧ k + 2 ≤ n + n / L ∧ hankelTwo k ≠ 0 := by
  have he : Irrational (Real.exp 1) :=
    OMA.R_Bugeaud01_problem_10_2_R1.transcendental_exp_one.irrational
  have hden : ∀ᶠ n in atTop, 8 ^ (2 * L) ≤ (ratio n).den :=
    tendsto_atTop.1 (ratio_den_tendsto he) (8 ^ (2 * L))
  filter_upwards [hden, eventually_ge_atTop (2 * L)] with n hd hn
  by_contra! hzero
  have hdet (j : ℕ) (hj : j + 2 ≤ n / L) :
      rounded (n + j) * rounded (n + (j + 2)) = rounded (n + (j + 1)) ^ 2 := by
    have h := sub_eq_zero.mp (hzero (n + j) (by omega) (by omega))
    simp only [roundExp, ← rounded_int, Nat.add_assoc] at h
    exact_mod_cast h
  have hdvd : (ratio n).den ^ (n / L) ∣ rounded n := by
    simpa [ratio] using
      denominator_power_dvd (fun j => rounded (n + j)) (n / L)
        (fun j => rounded_pos (n + j)) hdet
  have hle : (ratio n).den ^ (n / L) ≤ rounded n := Nat.le_of_dvd (rounded_pos _) hdvd
  have hq : 1 ≤ n / L := (Nat.le_div_iff_mul_le hL).2 (by omega)
  have hlen : n ≤ (2 * L) * (n / L) := by
    calc
      n ≤ L * (n / L + 1) := (Nat.lt_mul_div_succ n hL).le
      _ ≤ L * (2 * (n / L)) := Nat.mul_le_mul_left L (by omega)
      _ = (2 * L) * (n / L) := by ring
  have hpow : (8 : ℕ) ^ n ≤ (ratio n).den ^ (n / L) := by
    calc
      (8 : ℕ) ^ n ≤ 8 ^ ((2 * L) * (n / L)) := pow_le_pow_right₀ (by norm_num) hlen
      _ = (8 ^ (2 * L)) ^ (n / L) := pow_mul _ _ _
      _ ≤ (ratio n).den ^ (n / L) := pow_le_pow_left₀ (Nat.zero_le _) hd _
  have hreal : (8 : ℝ) ^ n ≤ (rounded n : ℝ) := by exact_mod_cast hpow.trans hle
  have hnpos : 0 < n := by omega
  exact (not_lt_of_ge hreal) ((rounded_le n).trans_lt (two_mul_exp_lt_eight_pow hnpos))

/-- Eventually every interval from `n` through `n + n / L` contains an
exponential rounding error at least `gapConstant * exp (-(n + n / L))`. -/
theorem eventually_exists_expError_ge_in_short_interval (L : ℕ) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∃ j ∈ Finset.Icc n (n + n / L),
      gapConstant * Real.exp (-((n + n / L : ℕ) : ℝ)) ≤ expError j := by
  filter_upwards [eventually_exists_hankelTwo_ne_zero_in_short_interval L hL] with n hn
  obtain ⟨k, hnk, hk, hD⟩ := hn
  obtain ⟨j, hj, herr⟩ := exists_expError_ge_of_hankelTwo_ne_zero hD
  obtain ⟨hkj, hjk⟩ := Finset.mem_Icc.mp hj
  refine ⟨j, Finset.mem_Icc.mpr ⟨hnk.trans hkj, hjk.trans hk⟩, ?_⟩
  have hcast : (k : ℝ) ≤ ((n + n / L : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ n + n / L by omega)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hcast))
    gapConstant_pos.le).trans herr

end BlockGap

#print axioms BlockGap.eventually_exists_hankelTwo_ne_zero_in_short_interval
#print axioms BlockGap.eventually_exists_expError_ge_in_short_interval
