import FormalConjectures.OEIS.«212496»

/-! The finite H2 window conditional on a uniform estimate for the sequence. -/

namespace Window19

def Good (j i : ℕ) : Prop :=
  let a := 10000 * j ^ 2 + i * j;
  let m := a + j;
  -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) + (j : ℝ) / (a : ℝ) <
    (OeisA212496.b m : ℝ)

lemma good_of_published_bound {j i : ℕ} (hj : 250000 ≤ j) (hi : i < 20001)
    (hb : let a := 10000 * j ^ 2 + i * j;
          let m := a + j;
          -(5/2 : ℝ) ≤ (OeisA212496.b m : ℝ) * Real.sqrt (m : ℝ)) : Good j i := by
  let a := 10000 * j ^ 2 + i * j
  let m := a + j
  change -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) + (j : ℝ) / (a : ℝ) <
    (OeisA212496.b m : ℝ)
  change -(5/2 : ℝ) ≤ (OeisA212496.b m : ℝ) * Real.sqrt (m : ℝ) at hb
  have hj' : (250000 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  have hi' : (i : ℝ) ≤ 20000 := by exact_mod_cast (show i ≤ 20000 by omega)
  have ha : (a : ℝ) = 10000 * (j : ℝ)^2 + (i : ℝ) * j := by push_cast [a] <;> rfl
  have hm : (m : ℝ) = (a : ℝ) + j := by push_cast [m] <;> rfl
  have ha_low : 10000 * (j : ℝ)^2 ≤ (a : ℝ) := by
    rw [ha]
    exact le_add_of_nonneg_right (by positivity)
  have ha_big : (10000 : ℝ) * 250000^2 ≤ (a : ℝ) := by
    apply le_trans _ ha_low
    gcongr
  have ha0 : (0 : ℝ) < a := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hexp (n : ℕ) (hn : n ≠ 0) : Real.exp (n : ℝ) < (3 : ℝ)^n := by
    rw [← mul_one (n : ℝ), Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le hn
  have hlog : 27 < Real.log (a : ℝ) := by
    rw [Real.lt_log_iff_exp_lt ha0]
    exact (hexp 27 (by decide)).trans_le (le_trans (by norm_num) ha_big)
  have hloglog : 3 < Real.log (Real.log (a : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact (hexp 3 (by decide)).trans_le (le_trans (by norm_num) hlog.le)
  have hs : Real.sqrt (m : ℝ) ≤ 200 * (j : ℝ) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right hi' hj0.le,
      mul_nonneg (show 0 ≤ (j : ℝ) - 1 by linarith) hj0.le]
  have hratio : (j : ℝ) * Real.sqrt (m : ℝ) / (a : ℝ) ≤ 1/50 := by
    apply (div_le_iff₀ ha0).2
    nlinarith [mul_le_mul_of_nonneg_left hs hj0.le]
  have hs0 := Real.sqrt_pos.2 hm0
  apply (lt_of_mul_lt_mul_right _ hs0.le)
  calc
    _ = -Real.log (Real.log (a : ℝ)) +
        (j : ℝ) * Real.sqrt (m : ℝ) / (a : ℝ) := by
      rw [add_mul, div_mul_cancel₀ _ hs0.ne', div_mul_eq_mul_div₀]
    _ < -(5/2 : ℝ) := by linarith
    _ ≤ _ := hb

/-- The uniform finite estimate from Theorem 1.2(d) of arXiv:2007.14537,
stated as an explicit hypothesis. -/
def PaperFinite : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 750000000000000 →
    -(5/2 : ℝ) ≤ (OeisA212496.b m : ℝ) * Real.sqrt (m : ℝ)

lemma good_of_endpoint_le (h : PaperFinite) {j i : ℕ} (hj : 250000 ≤ j)
    (hi : i < 20001) (hm : 10000 * j ^ 2 + i * j + j ≤ 750000000000000) :
    Good j i := by
  apply good_of_published_bound hj hi
  exact h _ (by omega) hm

lemma good_of_row_le (h : PaperFinite) {j i : ℕ} (hj : 250000 ≤ j)
    (hjmax : j ≤ 273860) (hi : i < 20001) : Good j i := by
  apply good_of_endpoint_le h hj hi
  calc
    _ ≤ 10000 * 273860 ^ 2 + 20000 * 273860 + 273860 := by
      have hi' : i ≤ 20000 := by omega
      gcongr
    _ ≤ _ := by norm_num

#print axioms good_of_published_bound
#print axioms good_of_endpoint_le
#print axioms good_of_row_le

end Window19

