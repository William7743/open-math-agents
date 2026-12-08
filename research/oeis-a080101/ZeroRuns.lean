import FormalConjectures.OEIS.«80101»
import GapRuns
import NonemptyGaps
import WeightedGaps

/-! Runs of zero terms and recurrence of positive terms in OEIS A080101. -/

namespace OeisA80101

/-- The original sequence A080101 contains arbitrarily long runs of zeros after every cutoff. -/
theorem arbitrarily_long_zero_runs (B L : ℕ) :
    ∃ n ≥ B, ∀ j < L, a (n+j) = 0 := by
  obtain ⟨k,hk,empty⟩ := arbitrarily_long_empty_gap_runs B L
  refine ⟨k+1,by omega,?_⟩
  intro j hj
  rw [show k+1+j = (k+j)+1 by omega, a, if_neg (by omega)]
  exact Finset.card_eq_zero.mpr (empty j hj)

/-- The original sequence also has positive entries after every cutoff. -/
theorem positive_terms_recur (B : ℕ) : ∃ n ≥ B, 0 < a n := by
  obtain ⟨k,hk,hk'⟩ := exists_nonempty_gap_after B
  refine ⟨k+1,by omega,?_⟩
  rw [a, if_neg (by omega)]
  exact Finset.card_pos.mpr hk'

/-- Summing each gap's count with reciprocal right-prime weight gives a convergent series. -/
theorem summable_a_over_right_prime :
    Summable (fun i : ℕ => (a (i+1) : ℝ) / (Nat.nth Nat.Prime (i+1) : ℝ)) := by
  simpa only [a, Nat.succ_ne_zero, if_false, Nat.succ_sub_one] using summable_weighted_primePowGaps

end OeisA80101
#print axioms OeisA80101.arbitrarily_long_zero_runs
#print axioms OeisA80101.positive_terms_recur
#print axioms OeisA80101.summable_a_over_right_prime
