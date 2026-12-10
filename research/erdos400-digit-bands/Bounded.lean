import FormalConjectures.ErdosProblems.«400»

namespace DigitPack

/-
Binary-digit and factorial estimates adapted from the merged proof of Erdős Problem 400's
upper bound by @jonas-klesen.
Upstream license: Apache-2.0.
Source: https://github.com/lefttosolve2/open-math-agents/blob/31dcb624fe0798da7a8dce98871e7a88fb3ad97a/proofs/Erdos400.erdos_400.variants.upper_bound.lean
-/

open Nat Finset

private lemma digit_sum_le_log (m n : ℕ) (hmn : m ≤ n) : (Nat.digits 2 m).sum ≤ Nat.log 2 n + 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : (Nat.digits 2 m).sum ≤ (Nat.digits 2 m).length • 1 :=
      List.sum_le_card_nsmul _ _ (fun d hd => by
        have := Nat.digits_lt_base (by norm_num : 1 < 2) hd
        omega)
    rw [Nat.digits_len 2 m (by norm_num) (by omega), smul_eq_mul, mul_one] at h1
    have h2 : Nat.log 2 m ≤ Nat.log 2 n := Nat.log_mono_right hmn
    omega

private lemma legendre_two (m : ℕ) : m = padicValNat 2 (m !) + (Nat.digits 2 m).sum := by
  have h : 1 * padicValNat 2 (m !) = m - (Nat.digits 2 m).sum :=
    sub_one_mul_padicValNat_factorial (p := 2) m
  have h2 := Nat.digit_sum_le 2 m
  omega

private lemma le_of_factorial_dvd (a n : ℕ) (hn : 0 < n) (h : a ! ∣ n !) : a ≤ n := by
  by_contra hlt
  have h1 : n ! < a ! := (Nat.factorial_lt hn).2 (by omega)
  have h2 : a ! ≤ n ! := Nat.le_of_dvd (Nat.factorial_pos n) h
  omega

private lemma factorial_product_bound (k n : ℕ) (hn : 0 < n) (a : Fin k → ℕ) (h : (∏ i, (a i)!) ∣ n !) :
    (∑ i, a i) - n ≤ k * (Nat.log 2 n + 1) := by
  have hle : ∀ i, a i ≤ n := fun i =>
    le_of_factorial_dvd _ _ hn
      ((Finset.dvd_prod_of_mem (fun i => (a i)!) (Finset.mem_univ i)).trans h)
  have hpow : 2 ^ (∑ i, padicValNat 2 ((a i)!)) ∣ n ! := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => pow_padicValNat_dvd)).trans h
  have hv : ∑ i, padicValNat 2 ((a i)!) ≤ padicValNat 2 (n !) :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).1 hpow
  have hn' := legendre_two n
  have hsum : ∑ i, a i ≤ ∑ i, (padicValNat 2 ((a i)!) + (Nat.log 2 n + 1)) := by
    apply Finset.sum_le_sum
    intro i _
    have h1 := legendre_two (a i)
    have h2 := digit_sum_le_log (a i) n (hle i)
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

lemma g_ratio_bounded (k : ℕ) (hk : 2 ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 2 ≤ n → |(Erdos400.g k n : ℝ) / Real.log (n : ℝ)| ≤ M := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨(k : ℝ) * (2 / Real.log 2), mul_nonneg (by linarith) (by positivity), ?_⟩
  intro n hn
  have h2n : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2n : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) h2n
  have hlogn : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2 hlog2n
  have hg : Erdos400.g k n ≤ k * (Nat.log 2 n + 1) := by
    unfold Erdos400.g
    apply csSup_le'
    intro x hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact factorial_product_bound k n (by omega) a ha
  have hlog : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := by
    rw [le_div_iff₀ hlog2, ← Real.log_pow]
    exact Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have hone : 1 ≤ Real.log n / Real.log 2 := by
    rwa [le_div_iff₀ hlog2, one_mul]
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hlogn.le), div_le_iff₀ hlogn]
  calc
    (Erdos400.g k n : ℝ) ≤ (k : ℝ) * ((Nat.log 2 n : ℝ) + 1) := by exact_mod_cast hg
    _ ≤ (k : ℝ) * (Real.log n / Real.log 2 + Real.log n / Real.log 2) := by gcongr
    _ = (k : ℝ) * (2 / Real.log 2) * Real.log n := by ring

end DigitPack

#print axioms DigitPack.g_ratio_bounded

