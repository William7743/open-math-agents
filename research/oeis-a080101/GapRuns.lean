import LongRuns
import EmptyGaps
import ReciprocalPowers

namespace OeisA80101

/-- Arbitrarily far out, arbitrarily many consecutive prime gaps contain no prime powers. -/
theorem arbitrarily_long_empty_gap_runs (B L : ℕ) :
    ∃ k ≥ B, ∀ j < L, primePowGap (k+j) = ∅ := by
  let u := fun i : ℕ => 1 / ((Nat.nth Nat.Prime (i+1) : ℕ) : ℝ)
  have hpos (i : ℕ) : 0 < (Nat.nth Nat.Prime (i+1) : ℝ) := by
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i+1)).pos
  have dec : Antitone u := by
    intro i j hij
    apply one_div_le_one_div_of_le (hpos i)
    exact_mod_cast (Nat.nth_monotone Nat.infinite_setOfPred_prime) (Nat.add_le_add_right hij 1)
  obtain ⟨k,hk,miss⟩ := PrimeGapRuns.exists_run (A := fun i => (primePowGap i).Nonempty)
    (u := u) (fun i => (one_div_pos.mpr (hpos i)).le) dec not_summable_right_prime_reciprocals
    (summable_nonempty_gap_reciprocals summable_reciprocal_compositePrimePowers) B L
  exact ⟨k,hk,fun j hj => Finset.not_nonempty_iff_eq_empty.mp (miss j hj)⟩

end OeisA80101
#print axioms OeisA80101.arbitrarily_long_empty_gap_runs
