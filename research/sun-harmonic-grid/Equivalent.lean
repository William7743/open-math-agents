import Criterion

namespace SunRows

open OMA.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1

theorem tail_of_grid (grid : OMA.R_OeisA212496_conjecture_6_R1_H2_R1.H2) : H2 := by
  intro j i hj hi q a m _ _ _
  have hg := grid j i hj hi
  change -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) + (j : ℝ) / (a : ℝ) <
    (OeisA212496.b m : ℝ) at hg
  change ((SunDyadic.T m + SunDyadic.T (m/2) : ℚ) : ℝ) <
    Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) - (j : ℝ) / (a : ℝ)
  rw [SunDyadic.b_eq_neg_T_sub_T] at hg
  push_cast at hg ⊢
  rw [neg_div] at hg
  linarith only [hg]

theorem grid_iff_tail (paper : H1) :
    OMA.R_OeisA212496_conjecture_6_R1_H2_R1.H2 ↔ H2 :=
  ⟨tail_of_grid, main paper⟩

end SunRows

#print axioms SunRows.grid_iff_tail
