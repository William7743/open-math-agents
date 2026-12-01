import FormalConjectures.ErdosProblems.«367»

/-!
# Square divisors and the square-full part in Erdős Problem 367
-/

namespace Power367Square

/-- A square divisor of `n` whose root cubed bounds the square-full part. -/
theorem witness (n : ℕ) (hn : 0 < n) :
    ∃ d : ℕ, 0 < d ∧ d ^ 2 ∣ n ∧ Erdos367.B 2 n ≤ d ^ 3 := by
  have hprime (p : ℕ) (hp : p ∈ n.factorization.support) : p.Prime :=
    Nat.prime_of_mem_primeFactors hp
  refine ⟨∏ p ∈ n.factorization.support, p ^ (n.factorization p / 2), ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun p hp ↦ pow_pos (hprime p hp).pos _
  · rw [← Finset.prod_pow]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn.ne']
    change (∏ p ∈ n.factorization.support, (p ^ (n.factorization p / 2)) ^ 2) ∣
      ∏ p ∈ n.factorization.support, p ^ n.factorization p
    apply Finset.prod_dvd_prod_of_dvd
    intro p _
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  · rw [Erdos367.B, Finset.prod_filter, ← Finset.prod_pow]
    apply Finset.prod_le_prod
    · exact fun _ _ ↦ Nat.zero_le _
    intro p hp
    have hp1 : 1 ≤ p := (hprime p hp).pos
    split_ifs with hexp
    · rw [← pow_mul]
      exact pow_le_pow_right₀ hp1 (by omega)
    · exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (pow_ne_zero _ (hprime p hp).ne_zero))

end Power367Square
