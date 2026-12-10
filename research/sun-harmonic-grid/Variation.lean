import FormalConjectures.OEIS.«212496»

/-! Bounds on the variation of the signed harmonic sums. -/

namespace SignedWindow

open scoped ArithmeticFunction.Omega

private theorem b_succ (n : ℕ) :
    OeisA212496.b (n + 1) = OeisA212496.b n +
      (if (n + 1 + Ω (n + 1)) % 2 = 0 then (1 : ℚ) else -1) / (n + 1 : ℕ) := by
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  unfold OeisA212496.b
  rw [hset, Finset.sum_insert hnot, add_comm]

theorem abs_b_sub_le {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    |(OeisA212496.b v : ℝ) - (OeisA212496.b u : ℝ)| ≤
      ((v - u : ℕ) : ℝ) / (u : ℝ) := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ n hun ih =>
    have hstep :
        |(OeisA212496.b (n + 1) : ℝ) - (OeisA212496.b n : ℝ)| ≤
          (1 : ℝ) / (u : ℝ) := by
      rw [b_succ, Rat.cast_add, add_sub_cancel_left, Rat.cast_div, Rat.cast_natCast]
      rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))]
      have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
      have hunR : (u : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show u ≤ n + 1 by omega)
      by_cases hp : (n + 1 + Ω (n + 1)) % 2 = 0
      all_goals simpa [hp] using one_div_le_one_div_of_le huR hunR
    have hdiff : n + 1 - u = n - u + 1 := by omega
    calc
      _ = |((OeisA212496.b (n + 1) : ℝ) - (OeisA212496.b n : ℝ)) +
            ((OeisA212496.b n : ℝ) - (OeisA212496.b u : ℝ))| := by ring_nf
      _ ≤ _ := abs_add_le ..
      _ ≤ 1 / (u : ℝ) + ((n - u : ℕ) : ℝ) / (u : ℝ) := add_le_add hstep ih
      _ = _ := by push_cast [hdiff]; rw [add_div, add_comm]

end SignedWindow

#print axioms SignedWindow.abs_b_sub_le


