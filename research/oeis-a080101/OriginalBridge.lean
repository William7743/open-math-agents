import AllShortGaps
import FormalConjectures.OEIS.«80101»
import ShortGap
import RedmondSunGap

namespace OeisA80101

theorem a_le_two_of_short_gap {n : ℕ} (hn : n ≠ 0)
    (width : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n-1) + 4) : a n ≤ 2 := by
  rw [a, if_neg hn]
  exact card_primePow_le_two_of_short_gap_one_based hn width

theorem a_tail_le_one_of_redmondSun (rs : RedmondSunGap.Separation) {n : ℕ}
    (hn : 100000 < n) : a n ≤ 1 := by
  cases n with
  | zero => omega
  | succ i =>
    simp only [a, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    exact RedmondSunGap.tail_card_le_one rs (i := i) (by omega)

end OeisA80101
#print axioms OeisA80101.a_le_two_of_short_gap
#print axioms OeisA80101.a_tail_le_one_of_redmondSun

namespace OeisA80101
theorem a_le_two_of_gap_at_most_six (n : ℕ)
    (h : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n-1) + 6) : a n ≤ 2 := by
  cases n with
  | zero => simp [a]
  | succ i =>
    simp only [a, Nat.succ_ne_zero, if_false, Nat.succ_sub_one]
    exact all_gaps_of_width_at_most_six i h

end OeisA80101
#print axioms OeisA80101.a_le_two_of_gap_at_most_six
