import Bounded
import Carries
import Digits

/-!
# The pointwise upper bound in Erdős problem 400

The analytic step of Eric Li's [Theorem 1.2](https://arxiv.org/html/2606.23661v2#S1.Thmtheorem2)
applies the logarithmic bound for the excess once more to its binary digit sum.
-/

open Filter
open scoped BigOperators

namespace DigitPack

private theorem natLog_two_le_div_log {n : ℕ} (hn : n ≠ 0) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2, ← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn)

private theorem binary_digit_sum_le_log {v : ℕ} {y : ℝ}
    (hy : 1 ≤ y) (hv : (v : ℝ) ≤ y) :
    ((Nat.digits 2 v).sum : ℝ) ≤ Real.log y / Real.log 2 + 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases Nat.eq_zero_or_pos v with rfl | hvpos
  · simp only [Nat.digits_zero, List.sum_nil, Nat.cast_zero]
    have := div_nonneg (Real.log_nonneg hy) hlog2.le
    linarith
  · have hdigits : (Nat.digits 2 v).sum ≤ (Nat.digits 2 v).length • 1 :=
      List.sum_le_card_nsmul _ _ fun d hd => by
        have := Nat.digits_lt_base (by norm_num : 1 < 2) hd
        omega
    rw [Nat.length_digits 2 v (by norm_num) hvpos.ne', smul_eq_mul, mul_one] at hdigits
    have hvreal : (0 : ℝ) < v := by exact_mod_cast hvpos
    calc
      ((Nat.digits 2 v).sum : ℝ) ≤ (Nat.log 2 v : ℝ) + 1 := by exact_mod_cast hdigits
      _ ≤ Real.log (v : ℝ) / Real.log 2 + 1 :=
        add_le_add (natLog_two_le_div_log hvpos.ne') le_rfl
      _ ≤ Real.log y / Real.log 2 + 1 :=
        add_le_add (div_le_div_of_nonneg_right (Real.log_le_log hvreal hv) hlog2.le) le_rfl

/-- A logarithmically bounded excess satisfying a binary carry estimate has a pointwise
upper bound with a binary logarithm of the logarithm as its lower-order term. -/
theorem eventually_le_log_add_log_log_of_carries {v : ℕ → ℕ} {b c : ℕ} {M : ℝ}
    (hb : 0 < b)
    (hcarry : ∀ᶠ n in atTop, v n ≤ c * Nat.log 2 (b * n) + (Nat.digits 2 (v n)).sum)
    (hcoarse : ∀ᶠ n in atTop, (v n : ℝ) ≤ M * Real.log (n : ℝ)) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      (v n : ℝ) ≤ (c : ℝ) * Real.log (n : ℝ) / Real.log 2 +
        Real.log (Real.log (n : ℝ)) / Real.log 2 + C := by
  let A := max 1 M
  have hA : 1 ≤ A := le_max_left _ _
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨(c : ℝ) * Real.log (b : ℝ) / Real.log 2 + Real.log A / Real.log 2 + 1, ?_⟩
  filter_upwards [hcarry, hcoarse, hlog.eventually_ge_atTop 1,
    eventually_ge_atTop (2 : ℕ)] with n hc hv hlogn hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlogn
  have hAscale : 1 ≤ A * Real.log (n : ℝ) := by
    simpa only [one_mul] using mul_le_mul hA hlogn zero_le_one hApos.le
  have hvscale : (v n : ℝ) ≤ A * Real.log (n : ℝ) :=
    hv.trans (mul_le_mul_of_nonneg_right (le_max_right 1 M) hlogn_pos.le)
  have hlength : (Nat.log 2 (b * n) : ℝ) ≤
      (Real.log (b : ℝ) + Real.log (n : ℝ)) / Real.log 2 := by
    have h := natLog_two_le_div_log (Nat.mul_ne_zero hb.ne' (by omega : n ≠ 0))
    simpa only [Nat.cast_mul, Real.log_mul hbpos.ne' hnpos.ne'] using h
  have hdigit : ((Nat.digits 2 (v n)).sum : ℝ) ≤
      (Real.log A + Real.log (Real.log (n : ℝ))) / Real.log 2 + 1 := by
    simpa only [Real.log_mul hApos.ne' hlogn_pos.ne'] using binary_digit_sum_le_log hAscale hvscale
  calc
    (v n : ℝ) ≤ (c : ℝ) * (Nat.log 2 (b * n) : ℝ) + ((Nat.digits 2 (v n)).sum : ℝ) := by
      exact_mod_cast hc
    _ ≤ (c : ℝ) * ((Real.log (b : ℝ) + Real.log (n : ℝ)) / Real.log 2) +
        ((Real.log A + Real.log (Real.log (n : ℝ))) / Real.log 2 + 1) :=
      add_le_add (mul_le_mul_of_nonneg_left hlength (Nat.cast_nonneg c)) hdigit
    _ = _ := by ring

/-- Eric Li's pointwise upper bound, Theorem 1.2 of arXiv:2606.23661v2. -/
theorem pointwise_upper_bound (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, ∀ᶠ n in atTop,
      (Erdos400.g k n : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * Real.log (n : ℝ) / Real.log 2 +
        Real.log (Real.log (n : ℝ)) / Real.log 2 + C := by
  obtain ⟨M, _, hM⟩ := g_ratio_bounded k hk
  apply eventually_le_log_add_log_log_of_carries (b := k) (M := M) (by omega)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    obtain ⟨a, hdvd, hmax⟩ := excess_attained (k := k) hn
    by_cases hbelow : n ≤ ∑ i, a i
    · have hsum : (∑ i, a i) ≤ k * n := calc
        (∑ i, a i) ≤ ∑ _ : Fin k, n := Finset.sum_le_sum fun i _ => box_of_dvd hn hdvd i
        _ = k * n := by simp
      rw [← hmax]
      exact (OMAErdos400.Carries.excess_le_carries_add_binary_digit_sum a hbelow hdvd).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.log_mono_right hsum)) _)
    · have hzero : Erdos400.g k n = 0 := by omega
      rw [hzero]
      exact Nat.zero_le _
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    exact (div_le_iff₀ hlogn).mp ((le_abs_self _).trans (hM n hn))

end DigitPack

#print axioms DigitPack.eventually_le_log_add_log_log_of_carries
#print axioms DigitPack.pointwise_upper_bound
