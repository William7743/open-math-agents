import FormalConjectures.OEIS.«212496»
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

namespace SunDyadic

open scoped ArithmeticFunction.Omega
open ArithmeticFunction (liouville)

/-- The reciprocal-weighted partial sums of the Liouville function. -/
def T (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.Icc 1 n, (liouville k : ℚ) / (k : ℚ)

private theorem sum_Icc_succ (f : ℕ → ℚ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n + 1), f k) =
      (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) := by
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hset, Finset.sum_insert hnot, add_comm]

private theorem T_succ (n : ℕ) :
    T (n + 1) = T n + (liouville (n + 1) : ℚ) / (n + 1 : ℕ) :=
  sum_Icc_succ _ n

private theorem b_succ (n : ℕ) :
    OeisA212496.b (n + 1) = OeisA212496.b n +
      ((-1 : ℚ) ^ (n + 1) * (liouville (n + 1) : ℚ)) / (n + 1 : ℕ) := by
  unfold OeisA212496.b
  rw [sum_Icc_succ, ArithmeticFunction.liouville_apply (by omega : n + 1 ≠ 0)]
  push_cast
  rw [← pow_add, neg_one_pow_eq_ite]
  simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]

private theorem liouville_two : liouville 2 = -1 := by
  rw [ArithmeticFunction.liouville_apply (by decide : (2 : ℕ) ≠ 0)]
  decide +kernel

/-- The signed sum in A212496 is the negative sum of two Liouville partial sums. -/
theorem b_eq_neg_T_sub_T (n : ℕ) :
    OeisA212496.b n = -T n - T (n / 2) := by
  induction n with
  | zero => simp [OeisA212496.b, T]
  | succ n ih =>
    rw [b_succ, T_succ, ih]
    by_cases he : (n + 1) % 2 = 0
    · have heven : Even (n + 1) := by
        rw [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
        exact he
      have hhalf : (n + 1) / 2 = n / 2 + 1 := by omega
      have hdouble : n + 1 = 2 * (n / 2 + 1) := by omega
      have hliouville : liouville (n + 1) = -liouville (n / 2 + 1) := calc
        _ = liouville (2 * (n / 2 + 1)) := congrArg liouville hdouble
        _ = _ := by rw [ArithmeticFunction.liouville_apply_mul, liouville_two, neg_one_mul]
      have hcast : ((n + 1 : ℕ) : ℚ) = 2 * ((n / 2 + 1 : ℕ) : ℚ) := by
        exact_mod_cast hdouble
      rw [hhalf, T_succ, heven.neg_one_pow, one_mul, hliouville, Int.cast_neg, hcast]
      ring
    · have hodd : Odd (n + 1) := by
        rw [← Nat.not_even_iff_odd, even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero]
        exact he
      have hhalf : (n + 1) / 2 = n / 2 := by omega
      rw [hhalf, hodd.neg_one_pow]
      ring

end SunDyadic

#print axioms SunDyadic.b_eq_neg_T_sub_T
