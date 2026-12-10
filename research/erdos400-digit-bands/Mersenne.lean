import FormalConjectures.ErdosProblems.«400»
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Exact values of `Erdos400.g 2` at Mersenne indices

If the total of two admissible factorial arguments exceeded `2^m`, each
term in Legendre's formula would be at least the corresponding term for
`(2^m - 1)!`. The term at the first power of two would be strictly larger.
-/

open scoped BigOperators

namespace DigitPack

private theorem add_le_power_of_two_of_factorial_dvd {m a b : ℕ} (hm : 1 ≤ m)
    (hdvd : a.factorial * b.factorial ∣ ((2 : ℕ)^m - 1).factorial) :
    a + b ≤ (2 : ℕ)^m := by
  let n := (2 : ℕ)^m - 1
  change a.factorial * b.factorial ∣ n.factorial at hdvd
  have hpow : 2 ≤ (2 : ℕ)^m := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm
  have hn : 0 < n := by dsimp [n]; omega
  have hn_succ : n + 1 = (2 : ℕ)^m := by dsimp [n]; omega
  have within {x : ℕ} (h : x.factorial ∣ n.factorial) : x ≤ n :=
    le_of_not_gt fun hlt =>
      (not_lt_of_ge (Nat.le_of_dvd (Nat.factorial_pos n) h))
        (Nat.factorial_lt_of_lt hn hlt)
  have ha := within ((Nat.dvd_mul_right _ _).trans hdvd)
  have hb := within ((Nat.dvd_mul_left _ _).trans hdvd)
  by_contra! hsum
  have hterm (i : ℕ) (hi : i ∈ Finset.Ico 1 (m + 1)) :
      n / 2^i ≤ a / 2^i + b / 2^i := by
    have hi' : i ≤ m := by have := (Finset.mem_Ico.mp hi).2; omega
    have hdiv : (2 : ℕ)^i ∣ n + 1 := by
      rw [hn_succ]
      exact Nat.pow_dvd_pow 2 hi'
    have hle : (n + 1) / 2^i ≤ (a + b) / 2^i :=
      Nat.div_le_div_right (by omega)
    rw [Nat.succ_div_of_dvd hdiv, Nat.add_div (by positivity)] at hle
    split at hle <;> omega
  have hstrict : n / 2 < a / 2 + b / 2 := by
    obtain ⟨t, ht⟩ : 2 ∣ (2 : ℕ)^m := by simpa using Nat.pow_dvd_pow 2 hm
    omega
  have hlog {x : ℕ} (hx : x ≤ n) : Nat.log 2 x < m + 1 := by
    apply Nat.log_lt_of_lt_pow' (by omega)
    exact hx.trans_lt ((show n < (2 : ℕ)^m by omega).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ m)))
  have hv := (Nat.factorization_prime_le_iff_dvd
    (Nat.mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b))
    (Nat.factorial_ne_zero n)).mpr hdvd 2 Nat.prime_two
  rw [Nat.factorization_mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b),
    Finsupp.coe_add, Pi.add_apply, Nat.factorization_factorial Nat.prime_two (hlog ha),
    Nat.factorization_factorial Nat.prime_two (hlog hb),
    Nat.factorization_factorial Nat.prime_two (hlog le_rfl), ← Finset.sum_add_distrib] at hv
  have hOne : 1 ∈ Finset.Ico 1 (m + 1) :=
    Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hm⟩
  exact (not_lt_of_ge hv) (Finset.sum_lt_sum hterm ⟨1, hOne, by simpa using hstrict⟩)

/-- With two factorial arguments the maximum excess at `2^m - 1` is one. -/
theorem g_two_mersenne (m : ℕ) (hm : 1 ≤ m) : Erdos400.g 2 (2^m - 1) = 1 := by
  apply le_antisymm _ (Erdos400.erdos_400.variants.g_pos 2 (2^m - 1) le_rfl)
  unfold Erdos400.g
  apply csSup_le'
  rintro _ ⟨a, ha, rfl⟩
  rw [Fin.prod_univ_two] at ha
  rw [Fin.sum_univ_two]
  have := add_le_power_of_two_of_factorial_dvd hm ha
  omega

end DigitPack

#print axioms DigitPack.g_two_mersenne
