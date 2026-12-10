import OMAReductions.R_Bugeaud01_problem_10_2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Finset
open scoped Topology

namespace OMA.FactorialApproximation

def q (n : ℕ) : ℕ := n.factorial

def p (n : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), n.factorial / i.factorial

private theorem ratio_eq_sum (n : ℕ) :
    (p n : ℝ) / (q n : ℝ) = ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / i.factorial := by
  rw [p, q, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hd := Nat.factorial_dvd_factorial (show i ≤ n from Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  rw [Nat.cast_div hd (by positivity : (i.factorial : ℝ) ≠ 0)]
  field_simp

private theorem one_error (n : ℕ) :
    |Real.exp 1 - (p n : ℝ) / (q n : ℝ)| ≤ 2 / (n.factorial : ℝ) := by
  have hb := Real.exp_bound (x := 1) (by norm_num) (Nat.succ_pos n)
  rw [ratio_eq_sum]
  simp only [abs_one, one_pow, one_mul] at hb
  refine hb.trans ?_
  have hfn : (0 : ℝ) < n.factorial := by positivity
  have hns : (0 : ℝ) < n + 1 := by positivity
  have hle : (n.factorial : ℝ) ≤ (n + 1).factorial := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  calc
    _ = ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) / ((n + 1).factorial : ℝ) := by
      simp only [Nat.cast_succ]
      rw [div_div, mul_comm ((n : ℝ) + 1)]
    _ ≤ 2 / ((n + 1).factorial : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (div_le_iff₀ hns).2 (by linarith)
    _ ≤ 2 / (n.factorial : ℝ) := div_le_div_of_nonneg_left (by norm_num) hfn hle

theorem uniform_approx : ∀ᶠ n : ℕ in Filter.atTop, ∀ k : ℕ, k ≤ 2 * n →
    |Real.exp (k : ℝ) - ((p n : ℝ) / (q n : ℝ)) ^ k| ≤ Real.exp (-(n : ℝ)) := by
  have hlim := (FloorSemiring.tendsto_pow_div_factorial_atTop (Real.exp 4)).const_mul (4 : ℝ)
  have hsmall : ∀ᶠ n : ℕ in atTop, 4 * (Real.exp 4 ^ n / (n.factorial : ℝ)) < 1 := by
    apply (show Tendsto (fun n : ℕ => 4 * (Real.exp 4 ^ n / (n.factorial : ℝ))) atTop (𝓝 0)
      by simpa only [mul_zero] using hlim).eventually_lt_const
    norm_num
  filter_upwards [hsmall] with n hn
  intro k hk
  have ha : 0 ≤ (p n : ℝ) / (q n : ℝ) := by positivity
  have hab : (p n : ℝ) / (q n : ℝ) ≤ Real.exp 1 := by
    rw [ratio_eq_sum]
    simpa only [one_pow] using Real.sum_le_exp_of_nonneg (x := 1) zero_le_one (n + 1)
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have hk' : (k : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk
  have hn' : (n : ℝ) ≤ Real.exp (n : ℝ) := by
    linarith [Real.add_one_le_exp (n : ℝ)]
  have hpow : Real.exp 1 ^ (k - 1) ≤ Real.exp (2 * (n : ℝ)) := by
    calc
      _ ≤ Real.exp 1 ^ (2 * n) := pow_le_pow_right₀ he (by omega)
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hcast : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    simpa using Real.exp_nat_mul 1 k
  calc
    _ ≤ |Real.exp 1 - (p n : ℝ) / (q n : ℝ)| * (k : ℝ) * Real.exp 1 ^ (k - 1) := by
      rw [hcast]
      simpa only [abs_of_nonneg ha, abs_of_nonneg (Real.exp_nonneg _), max_eq_left hab] using
        abs_pow_sub_pow_le (Real.exp 1) ((p n : ℝ) / (q n : ℝ)) k
    _ ≤ 2 / (n.factorial : ℝ) * (2 * (n : ℝ)) * Real.exp (2 * (n : ℝ)) := by
      gcongr
      exact one_error n
    _ ≤ 2 / (n.factorial : ℝ) * (2 * Real.exp (n : ℝ)) * Real.exp (2 * (n : ℝ)) := by
      gcongr
    _ = (4 * (Real.exp 4 ^ n / (n.factorial : ℝ))) * Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_nat_mul]
      calc
        _ = (4 / (n.factorial : ℝ)) * (Real.exp (n : ℝ) * Real.exp (2 * (n : ℝ))) := by ring
        _ = (4 / (n.factorial : ℝ)) * (Real.exp ((n : ℝ) * 4) * Real.exp (-(n : ℝ))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
        _ = _ := by ring
    _ ≤ Real.exp (-(n : ℝ)) := by
      simpa using mul_le_mul_of_nonneg_right hn.le (Real.exp_nonneg (-(n : ℝ)))

end OMA.FactorialApproximation

-- Credit: @William7743
theorem OMA.solution : OMA.R_Bugeaud01_problem_10_2_R1_H2_R1.H1 :=
  OMA.FactorialApproximation.uniform_approx
