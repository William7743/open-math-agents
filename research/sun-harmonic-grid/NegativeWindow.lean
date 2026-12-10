import FiniteWindow
import Variation

namespace Window19

/-- One nonnegative partial sum in the last hundred mesh steps is enough to
certify this endpoint, provided the witness lies above the row's base. -/
theorem good_of_nearby_nonnegative {j i n : ℕ} (hj : 250000 ≤ j) (hi : i < 20001)
    (hn : 10000 * j ^ 2 ≤ n) (hnm : n ≤ 10000 * j ^ 2 + i * j + j)
    (hd : 10000 * j ^ 2 + i * j + j ≤ n + 100 * j)
    (hb : 0 ≤ OeisA212496.b n) : Good j i := by
  let m := 10000 * j ^ 2 + i * j + j
  have hj' : 0 < j := by omega
  have hn' : 0 < n := lt_of_lt_of_le (by positivity : 0 < 10000 * j ^ 2) hn
  have hm : n ≤ m := hnm
  have hdelta : m - n ≤ 100 * j := by dsimp [m]; omega
  have hi' : i * j ≤ 20000 * j := Nat.mul_le_mul_right _ (by omega)
  have hjj : j ≤ j ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right j (show 1 ≤ j by omega)
  have hm' : m ≤ (200*j)^2 := by dsimp [m]; nlinarith only [hi', hjj]
  have hroot : Real.sqrt (m : ℝ) ≤ 200 * (j : ℝ) := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, by exact_mod_cast hm'⟩
  have hr : 0 ≤ Real.sqrt (m : ℝ) := Real.sqrt_nonneg _
  have hv := (abs_le.mp (SignedWindow.abs_b_sub_le hn' hm)).1
  have hbn : (0 : ℝ) ≤ OeisA212496.b n := by exact_mod_cast hb
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'
  have hbd : ((m-n : ℕ) : ℝ) / n ≤ (100 * (j : ℝ)) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast hdelta) hn0.le
  have hlow : -(100 * (j : ℝ) / n) ≤ (OeisA212496.b m : ℝ) := by linarith
  have hprod : (100 * (j : ℝ) / n) * Real.sqrt (m : ℝ) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
    have hnr : 10000 * (j : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ 100*(j:ℝ))
    nlinarith only [hmul, hnr]
  apply good_of_published_bound hj hi
  change -(5/2 : ℝ) ≤ (OeisA212496.b m : ℝ) * Real.sqrt (m : ℝ)
  have hlow' := mul_le_mul_of_nonneg_right hlow hr
  linarith

end Window19

#print axioms Window19.good_of_nearby_nonnegative
