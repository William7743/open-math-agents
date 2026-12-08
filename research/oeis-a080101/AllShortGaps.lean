import WidthSix
import Mathlib.Tactic.IntervalCases

namespace OeisA80101

/-- Every gap between consecutive primes of width at most six satisfies the A080101 bound. -/
theorem all_gaps_of_width_at_most_six (i : ℕ)
    (width : Nat.nth Nat.Prime (i+1) ≤ Nat.nth Nat.Prime i + 6) :
    ((Finset.Ioo (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime (i+1))).filter IsPrimePow).card ≤ 2 := by
  by_cases small : i < 4
  · apply card_primePow_le_two_of_short_gap
    interval_cases i <;>
      simp only [Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five, Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven] <;>
      decide
  · have h := (Nat.nth_monotone Nat.infinite_setOfPred_prime) (show 4 ≤ i by omega)
    rw [Nat.nth_prime_four_eq_eleven] at h
    have large : 9 < Nat.nth Nat.Prime i := lt_of_lt_of_le (by decide : 9 < 11) h
    exact card_primePow_le_two_of_width_six
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i) large width

end OeisA80101
#print axioms OeisA80101.all_gaps_of_width_at_most_six
