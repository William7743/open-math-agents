import GridArithmetic
import RowBound

namespace SunRows

/-- The sign consequence of Theorem 1.3 (1.14) of Mossinghoff and Trudgian. -/
def PositiveCofinal : Prop := ∀ N : ℕ, ∃ n ≥ N, 0 < OeisA212496.b n

/-- A cofinal sequence of nonnegative samples certifies entire rows of the mesh. -/
theorem cofinal_complete_rows (hp : PositiveCofinal) (J : ℕ) :
    ∃ j ≥ max J 250000, ∀ i < 20001, RowBounds.Good j i := by
  obtain ⟨T, hT⟩ := exists_nat_gt (Real.exp (Real.exp 300))
  let B := max T (max J 250000)
  obtain ⟨n,hn,hb⟩ := hp (10000 * B ^ 2)
  have hB : max J 250000 ≤ B := le_max_right _ _
  obtain ⟨j,i,_,hj,hi,hlo,hhi⟩ :=
    GridArithmetic.exists_grid_cell_of_ge (show 10000 ≤ B by omega) hn
  have hTj : T ≤ j := (le_max_left _ _).trans hj
  have hjp : 0 < j := by omega
  have hj2 : j ≤ j^2 := by simpa [pow_two] using Nat.mul_le_mul_right j (show 1 ≤ j by omega)
  have hq : T ≤ 10000*j^2 := by omega
  have hcast : Real.exp (Real.exp 300) < ((10000*j^2 : ℕ) : ℝ) :=
    lt_of_lt_of_le hT (by exact_mod_cast hq)
  have hlog : 300 ≤ Real.log (Real.log ((10000*j^2 : ℕ) : ℝ)) := by
    have h := Real.log_lt_log (Real.exp_pos _) hcast
    rw [Real.log_exp] at h
    have h' := Real.log_lt_log (Real.exp_pos _) h
    simpa only [Real.log_exp] using h'.le
  have hmul : i*j ≤ 20000*j := Nat.mul_le_mul_right _ (by omega)
  refine ⟨j,hB.trans hj,fun t ht => RowBounds.good_of_nonneg (by omega) ht (le_trans ?_ hlo) ?_ hb.le hlog⟩
  · omega
  · omega

end SunRows

#print axioms SunRows.cofinal_complete_rows
