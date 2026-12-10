import Mathlib

open Filter
open scoped Topology

namespace DigitPack

private theorem count_mul_sq_le (s : Finset ℕ) (u : ℕ → ℝ) (m r : ℝ)
    (hr : 0 ≤ r) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ n ∈ s, p n → r ≤ |u n - m|) :
    ((s.filter p).card : ℝ) * r^2 ≤ ∑ n ∈ s, (u n - m)^2 := by
  calc
    ((s.filter p).card : ℝ) * r^2 = ∑ _n ∈ s.filter p, r^2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ s.filter p, (u n - m)^2 := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hns, hnp⟩ := Finset.mem_filter.mp hn
      rw [← sq_abs (u n - m)]
      exact pow_le_pow_left₀ hr (hp n hns hnp) 2
    _ ≤ ∑ n ∈ s, (u n - m)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)

open scoped Classical in
theorem bands_of_variance (u : ℕ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hu : ∀ n, 2 ≤ n → 0 ≤ u n ∧ u n ≤ M)
    (hv : Tendsto (fun x : ℕ =>
      (∑ n ∈ Finset.Icc 2 x, (u n - (∑ j ∈ Finset.Icc 2 x, u j) / (x : ℝ))^2) / (x : ℝ))
      atTop (𝓝 0)) :
    ∃ K : ℕ, ∀ q : ℕ, 1 ≤ q → ∀ᶠ x : ℕ in atTop, ∃ t : ℕ, t ≤ K * q ∧
      (q : ℝ) * (((Finset.Icc 2 x).filter (fun n => ¬
        ((t : ℝ) / ((q : ℝ) * Real.log 2) ≤ u n ∧
          u n < (t : ℝ) / ((q : ℝ) * Real.log 2) + (2 / Real.log 2) / (q : ℝ)))).card : ℝ)
      ≤ (x : ℝ) := by
  let K := ⌈M * Real.log 2⌉₊
  have hK : M * Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
  refine ⟨K, ?_⟩
  intro q hq
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a : ℝ := (q : ℝ) * Real.log 2
  have ha : 0 < a := mul_pos hqpos hlog
  let r : ℝ := 1 / (2 * a)
  have hr : 0 < r := div_pos one_pos (mul_pos (by norm_num) ha)
  have hra : r * a = 1 / 2 := by
    dsimp only [r]
    field_simp [ha.ne']
  have hsmall := (tendsto_order.mp hv).2 (r^2 / (q : ℝ)) (div_pos (pow_pos hr _) hqpos)
  filter_upwards [eventually_ge_atTop (2 : ℕ), hsmall] with x hx hvariance
  have hxpos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  let s := Finset.Icc 2 x
  let m : ℝ := (∑ j ∈ s, u j) / (x : ℝ)
  have hcard : (s.card : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast (show s.card ≤ x by dsimp only [s]; rw [Nat.card_Icc]; omega)
  have hm : m ≤ M := by
    apply (div_le_iff₀ hxpos).mpr
    calc
      ∑ j ∈ s, u j ≤ ∑ _j ∈ s, M := by
        exact Finset.sum_le_sum (fun j hj => (hu j (Finset.mem_Icc.mp hj).1).2)
      _ = (s.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (x : ℝ) * M := mul_le_mul_of_nonneg_right hcard hM
      _ = M * (x : ℝ) := mul_comm _ _
  let t := ⌊m * a - 1 / 2⌋₊
  have ht : t ≤ K * q := by
    apply Nat.floor_le_of_le
    rw [Nat.cast_mul]
    calc
      m * a - 1 / 2 ≤ M * a := by linarith only [mul_le_mul_of_nonneg_right hm ha.le]
      _ = M * Real.log 2 * (q : ℝ) := by dsimp only [a]; ring
      _ ≤ (K : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_right hK hqpos.le
  let inside (n : ℕ) : Prop := (t : ℝ) / a ≤ u n ∧
    u n < (t : ℝ) / a + (2 / Real.log 2) / (q : ℝ)
  have hwidth : (2 / Real.log 2) / (q : ℝ) = 2 / a := by
    simp only [a, div_div, mul_comm (Real.log 2) (q : ℝ)]
  have hins (n : ℕ) (hn : n ∈ s) (hnr : |u n - m| < r) : inside n := by
    have hlo := mul_lt_mul_of_pos_right (abs_lt.mp hnr).1 ha
    have hhi := mul_lt_mul_of_pos_right (abs_lt.mp hnr).2 ha
    change (t : ℝ) / a ≤ u n ∧ u n < (t : ℝ) / a + (2 / Real.log 2) / (q : ℝ)
    rw [hwidth, ← add_div]
    refine ⟨(div_le_iff₀ ha).mpr ?_, (lt_div_iff₀ ha).mpr ?_⟩
    · by_cases ht0 : t = 0
      · rw [ht0, Nat.cast_zero]
        exact mul_nonneg (hu n (Finset.mem_Icc.mp hn).1).1 ha.le
      · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
        have hfloor : (t : ℝ) ≤ m * a - 1 / 2 :=
          Nat.floor_le ((Nat.floor_pos.mp htpos).trans' zero_le_one)
        linarith only [hfloor, hlo, hra]
    · have hfloor : m * a - 1 / 2 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith only [hfloor, hhi, hra]
  have hcount : ((s.filter (fun n => ¬ inside n)).card : ℝ) * r^2 ≤
      ∑ n ∈ s, (u n - m)^2 :=
    count_mul_sq_le s u m r hr.le _ (fun n hn hout => le_of_not_gt (fun hnr => hout (hins n hn hnr)))
  have hsum : (∑ n ∈ s, (u n - m)^2) ≤ r^2 / (q : ℝ) * (x : ℝ) :=
    ((div_lt_iff₀ hxpos).mp hvariance).le
  refine ⟨t, ht, ?_⟩
  change (q : ℝ) * ((s.filter (fun n => ¬ inside n)).card : ℝ) ≤ (x : ℝ)
  refine le_of_mul_le_mul_right ?_ (pow_pos hr 2)
  calc
    ((q : ℝ) * ((s.filter (fun n => ¬ inside n)).card : ℝ)) * r^2 =
        (q : ℝ) * (((s.filter (fun n => ¬ inside n)).card : ℝ) * r^2) := mul_assoc _ _ _
    _ ≤ (q : ℝ) * (r^2 / (q : ℝ) * (x : ℝ)) :=
      mul_le_mul_of_nonneg_left (hcount.trans hsum) hqpos.le
    _ = (x : ℝ) * r^2 := by field_simp [hqpos.ne']

end DigitPack

#print axioms DigitPack.bands_of_variance
