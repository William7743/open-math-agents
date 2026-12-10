import Variation

namespace RowBounds

def Good (j i : ℕ) : Prop :=
  let a := 10000 * j ^ 2 + i * j
  let m := a + j;
  -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) + (j : ℝ) / (a : ℝ) <
    (OeisA212496.b m : ℝ)

theorem good_of_nonneg {j i n : ℕ} (hj : 250000 ≤ j) (hi : i < 20001)
    (hn₁ : 10000 * j ^ 2 ≤ n) (hn₂ : n ≤ 10000 * j ^ 2 + 20001 * j)
    (hb : 0 ≤ OeisA212496.b n)
    (hlog : 300 ≤ Real.log (Real.log ((10000 * j ^ 2 : ℕ) : ℝ))) : Good j i := by
  let q := 10000 * j ^ 2
  change q ≤ n at hn₁
  change n ≤ q + 20001 * j at hn₂
  let a := q + i * j
  let m := a + j
  change -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) + (j : ℝ) / (a : ℝ) <
    (OeisA212496.b m : ℝ)
  have hjn : 0 < j := by omega
  have hjr : (0 : ℝ) < j := by exact_mod_cast hjn
  have hq : 0 < q := by dsimp [q]; positivity
  have hqa : q ≤ a := Nat.le_add_right q (i * j)
  have hqm : q ≤ m := hqa.trans (Nat.le_add_right a j)
  have hm₂ : m ≤ q + 20001 * j := by
    have h := Nat.mul_le_mul_right j (show i + 1 ≤ 20001 by omega)
    dsimp [m, a]
    rw [Nat.add_mul] at h
    simp only [Nat.one_mul] at h
    omega
  have hbn : (0 : ℝ) ≤ (OeisA212496.b n : ℝ) := by exact_mod_cast hb
  have hdist {u v : ℕ} (hqu : q ≤ u) (huv : u ≤ v)
      (hv : v ≤ q + 20001 * j) :
      |(OeisA212496.b v : ℝ) - (OeisA212496.b u : ℝ)| ≤ (5 / 2 : ℝ) / j := by
    have hu := hq.trans_le hqu
    have hur : (0 : ℝ) < u := by exact_mod_cast hu
    have hdu : v - u ≤ 20001 * j := by omega
    have hdr : ((v - u : ℕ) : ℝ) ≤ 20001 * (j : ℝ) := by exact_mod_cast hdu
    have hqr : (10000 : ℝ) * (j : ℝ)^2 ≤ u := by exact_mod_cast (show 10000 * j^2 ≤ u from hqu)
    apply (SignedWindow.abs_b_sub_le hu huv).trans
    rw [div_le_div_iff₀ hur hjr]
    nlinarith [mul_le_mul_of_nonneg_right hdr hjr.le]
  have hbm : -(5 / 2 : ℝ) / j ≤ (OeisA212496.b m : ℝ) := by
    rcases le_total n m with h | h
    · have h' := (abs_le.mp (hdist hn₁ h hm₂)).1
      rw [neg_div]
      linarith
    · have h' := (abs_le.mp (hdist hqm h hn₂)).2
      rw [neg_div]
      linarith
  have hq1 : (1 : ℝ) < q := by
    have : 1 < q := by
      dsimp [q]
      have : 0 < j ^ 2 := by positivity
      omega
    exact_mod_cast this
  have hqar : (q : ℝ) ≤ a := by exact_mod_cast hqa
  have har : (0 : ℝ) < a := by linarith
  have hlog' : 300 ≤ Real.log (Real.log (a : ℝ)) := by
    apply hlog.trans
    apply Real.log_le_log (Real.log_pos hq1)
    exact Real.log_le_log (by linarith) hqar
  have hspos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hq.trans_le hqm)
  have hmmax : (m : ℝ) ≤ (101 * (j : ℝ))^2 := by
    have hr : (m : ℝ) ≤ 10000 * (j : ℝ)^2 + 20001 * (j : ℝ) := by exact_mod_cast (show m ≤ 10000 * j^2 + 20001 * j from hm₂)
    have hjr1 : (250000 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [mul_nonneg hjr.le (sub_nonneg.mpr hjr1)]
  have hsmax : Real.sqrt (m : ℝ) ≤ 101 * (j : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hmmax⟩
  have hterm : (29 / 10 : ℝ) / j ≤ Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) := by
    rw [div_le_div_iff₀ hjr hspos]
    nlinarith [mul_le_mul_of_nonneg_right hlog' hjr.le]
  have herr : (j : ℝ) / a ≤ (1 / 10 : ℝ) / j := by
    rw [div_le_div_iff₀ har hjr]
    have haq : 10000 * (j : ℝ)^2 ≤ (a : ℝ) := by exact_mod_cast (show 10000 * j^2 ≤ a from hqa)
    nlinarith
  rw [neg_div] at hbm ⊢
  have he : (1 / 10 : ℝ) / j < (4 / 10 : ℝ) / j :=
    div_lt_div_of_pos_right (by norm_num) hjr
  have hcancel : (29 / 10 : ℝ) / j - (5 / 2 : ℝ) / j = (4 / 10 : ℝ) / j := by
    rw [← sub_div]
    norm_num
  linarith only [hterm, herr, he, hcancel, hbm]

end RowBounds

#print axioms RowBounds.good_of_nonneg










