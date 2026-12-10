import FourTerms

/-!
# Sparsity of two generalized square pyramidal numbers

A positive sum of two such numbers is determined by the sum and difference
of their indices. The cubic identity bounds these parameters on different
scales, giving at most `15 * T^5` representable integers up to `T^6`.
-/

namespace PyramidTwo

open OMA.S_oeis_a000330 Filter
open scoped Topology

local notation "P" => generalizedPolygonalPyramidal 4

private theorem sum_identity (a b : ℤ) :
    12 * (P a + P b) = (a + b + 1) * ((a + b + 1)^2 - 1 + 3 * (a - b)^2) := by
  have ha := PyramidFour.six_mul a
  have hb := PyramidFour.six_mul b
  linear_combination 2 * ha + 2 * hb

private theorem parameters_bounded {z s d T : ℤ} (hz : 0 < z) (hT : 1 ≤ T)
    (hbound : z ≤ T^6) (h : 12 * z = s * (s^2 - 1 + 3 * d^2)) :
    1 ≤ s ∧ s ≤ 3 * T^2 ∧ -(2 * T^3) ≤ d ∧ d ≤ 2 * T^3 := by
  have hs : 1 ≤ s := by
    by_contra! hnegative
    by_cases hzero : s = 0
    · rw [hzero, zero_mul] at h
      omega
    have hsneg : s ≤ -1 := by omega
    have hf : 0 ≤ s^2 - 1 + 3 * d^2 := by
      nlinarith [sq_nonneg (s + 1), sq_nonneg d]
    have hc := mul_nonpos_of_nonpos_of_nonneg (show s ≤ 0 by omega) hf
    omega
  have hspos : 0 ≤ s := by omega
  have hss : 1 ≤ s^2 := by nlinarith [sq_nonneg (s - 1)]
  have hf : 0 ≤ s^2 - 1 + 3 * d^2 := by nlinarith [sq_nonneg d]
  have hdprod : 3 * d^2 ≤ s * (s^2 - 1 + 3 * d^2) := by
    calc
      3 * d^2 ≤ s^2 - 1 + 3 * d^2 := by omega
      _ = 1 * (s^2 - 1 + 3 * d^2) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hs hf
  have hd2 : |d|^2 ≤ (2 * T^3)^2 := by
    rw [sq_abs]
    calc
      d^2 ≤ 4 * T^6 := by omega
      _ = (2 * T^3)^2 := by ring
  have hd := (abs_le.mp ((pow_le_pow_iff_left₀ (abs_nonneg d)
    (by positivity : 0 ≤ 2 * T^3) (by decide : (2 : ℕ) ≠ 0)).mp hd2))
  refine ⟨hs, ?_, hd.1, hd.2⟩
  by_cases hone : s = 1
  · rw [hone]
    have hT2 : 1 ≤ T^2 := by nlinarith [sq_nonneg (T - 1)]
    omega
  have hs2 : 2 ≤ s := by omega
  have hss2 : 2 ≤ s^2 := by nlinarith [sq_nonneg (s - 1)]
  have hc : s^3 ≤ 24 * T^6 := by
    calc
      s^3 = s * s^2 := by ring
      _ ≤ s * (2 * (s^2 - 1 + 3 * d^2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg d]) hspos
      _ = 24 * z := by linear_combination -2 * h
      _ ≤ _ := by omega
  have hT6 : 0 ≤ T^6 := by positivity
  have hsc : s^3 ≤ (3 * T^2)^3 := by
    calc
      _ ≤ 24 * T^6 := hc
      _ ≤ 27 * T^6 := by omega
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ hspos (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp hsc

/-- The positive integers representable as a sum of two generalized square pyramidal numbers. -/
def representable (n : ℕ) : Prop :=
  0 < n ∧ ∃ a b : ℤ, (n : ℤ) = P a + P b

/-- The representable positive integers at most `n`. -/
noncomputable def through (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter representable

private theorem through_mono : Monotone through := by
  classical
  intro x y hxy n hn
  simp only [through, Finset.mem_filter, Finset.mem_range] at hn ⊢
  exact ⟨by omega, hn.2⟩

/-- At most `15 * T^5` positive integers through `T^6` are representable. -/
theorem card_through_sixth (T : ℕ) (hT : 1 ≤ T) :
    (through (T^6)).card ≤ 15 * T^5 := by
  classical
  let t : ℤ := T
  have ht : 1 ≤ t := by
    change (1 : ℤ) ≤ (T : ℤ)
    exact_mod_cast hT
  let box := (Finset.Icc 1 (3 * t^2)) ×ˢ (Finset.Icc (-(2 * t^3)) (2 * t^3))
  let value (p : ℤ × ℤ) : ℕ := ((p.1 * (p.1^2 - 1 + 3 * p.2^2)) / 12).toNat
  have hsub : through (T^6) ⊆ box.image value := by
    intro n hn
    simp only [through, representable, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨ha, hp, a, b, he⟩ := hn
    have ha' : n ≤ T^6 := by omega
    let s := a + b + 1
    let d := a - b
    have heq : 12 * (n : ℤ) = s * (s^2 - 1 + 3 * d^2) := by
      rw [he]
      exact sum_identity a b
    obtain ⟨hs, hs', hd, hd'⟩ := parameters_bounded
      (show 0 < (n : ℤ) by exact_mod_cast hp) ht
      (show (n : ℤ) ≤ t^6 by
        change (n : ℤ) ≤ (T : ℤ)^6
        exact_mod_cast ha') heq
    apply Finset.mem_image.mpr
    refine ⟨(s, d), ?_, ?_⟩
    · simp only [box, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hs, hs'⟩, ⟨hd, hd'⟩⟩
    · dsimp [value]
      rw [← heq]
      have hdiv : (12 * (n : ℤ)) / 12 = n := by omega
      rw [hdiv, Int.toNat_natCast]
  have hcard_s : (Finset.Icc 1 (3 * t^2)).card = 3 * T^2 := by
    rw [Int.card_Icc]
    have hc : (3 * t^2 + 1 - 1) = ((3 * T^2 : ℕ) : ℤ) := by
      dsimp [t]
      ring
    rw [hc, Int.toNat_natCast]
  have hcard_d : (Finset.Icc (-(2 * t^3)) (2 * t^3)).card = 4 * T^3 + 1 := by
    rw [Int.card_Icc]
    have hc : (2 * t^3 + 1 - -(2 * t^3)) = ((4 * T^3 + 1 : ℕ) : ℤ) := by
      dsimp [t]
      ring
    rw [hc, Int.toNat_natCast]
  have hTpos : 0 < T := by omega
  have hT3 : 1 ≤ T^3 := Nat.succ_le_of_lt (pow_pos hTpos 3)
  calc
    _ ≤ (box.image value).card := Finset.card_le_card hsub
    _ ≤ box.card := Finset.card_image_le
    _ = (3 * T^2) * (4 * T^3 + 1) := by
      simp only [box, Finset.card_product, hcard_s, hcard_d]
    _ ≤ (3 * T^2) * (5 * T^3) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

private theorem exists_sixth_interval (n : ℕ) : ∃ r : ℕ, r^6 ≤ n ∧ n < (r + 1)^6 := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨r, hlo, hhi⟩ := ih
    by_cases h : n + 1 < (r + 1)^6
    · exact ⟨r, by omega, h⟩
    · have hpow : (r + 1)^6 < (r + 1 + 1)^6 :=
        pow_lt_pow_left₀ (Nat.lt_succ_self _) (Nat.zero_le _) (by decide)
      exact ⟨r + 1, by omega, by omega⟩

/-- The positive integers representable with two terms have natural density zero. -/
theorem density_zero :
    Tendsto (fun n : ℕ => ((through n).card : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt ((480 : ℝ) / ε)
  have hkpos : 0 < k := by
    have hc : 0 < (k : ℝ) := lt_trans (by positivity) hk
    exact_mod_cast hc
  refine eventually_atTop.mpr ⟨k^6, fun n hn => ?_⟩
  obtain ⟨r, hlo, hhi⟩ := exists_sixth_interval n
  have hkr : k ≤ r := by
    by_contra! hc
    have hpow : (r + 1)^6 ≤ k^6 := Nat.pow_le_pow_left (by omega) _
    omega
  have hrpos : 0 < r := by omega
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hlo
  have hc : (through n).card ≤ 15 * (r + 1)^5 :=
    (Finset.card_le_card (through_mono (le_of_lt hhi))).trans
      (card_through_sixth (r + 1) (by omega))
  have hpow : (r + 1)^5 ≤ (2 * r)^5 := Nat.pow_le_pow_left (by omega) _
  have hprod : (through n).card * r ≤ 480 * n := by
    calc
      _ ≤ (15 * (r + 1)^5) * r := Nat.mul_le_mul_right _ hc
      _ ≤ (15 * (2 * r)^5) * r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = 480 * r^6 := by ring
      _ ≤ 480 * n := Nat.mul_le_mul_left _ hlo
  have hrpos' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
  have hnpos' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hkr' : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hkr
  have hεr : (480 : ℝ) < ε * (r : ℝ) := by
    have h := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hk hkr')
    rwa [mul_comm] at h
  have hbound : ((through n).card : ℝ) < ε * (n : ℝ) := by
    apply (mul_lt_mul_iff_left₀ hrpos').mp
    calc
      _ ≤ 480 * (n : ℝ) := by exact_mod_cast hprod
      _ < (ε * (r : ℝ)) * (n : ℝ) := mul_lt_mul_of_pos_right hεr hnpos'
      _ = _ := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (div_lt_iff₀ hnpos').mpr hbound

end PyramidTwo

#print axioms PyramidTwo.card_through_sixth
#print axioms PyramidTwo.density_zero
