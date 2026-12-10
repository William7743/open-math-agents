import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

open Filter
open scoped Topology

namespace BlockGap

/-- Rational approximants to an irrational limit eventually avoid every bounded set of denominators. -/
theorem den_tendsto_of_irrational {q : ℕ → ℚ} {x : ℝ}
    (hq : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 x)) (hx : Irrational x) :
    Tendsto (fun n => (q n).den) atTop atTop := by
  have avoid (d : ℕ) : ∀ᶠ n in atTop, (q n).den ≠ d := by
    by_cases hd : d = 0
    · exact Eventually.of_forall fun n => hd.symm ▸ (q n).den_nz
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    have hx' : x * (d : ℝ) ∈ (Set.range ((↑) : ℤ → ℝ))ᶜ := by
      rintro ⟨m, hm⟩
      apply hx.ne_rational m (d : ℤ)
      rw [Int.cast_natCast]
      exact (eq_div_iff hd').mpr hm.symm
    have hqd := (hq.mul_const (d : ℝ)).eventually
      (Real.isClosed_range_intCast.isOpen_compl.mem_nhds hx')
    filter_upwards [hqd] with n hn he
    apply hn
    refine ⟨(q n).num, ?_⟩
    rw [← he, Rat.cast_def, div_mul_cancel₀]
    exact_mod_cast (q n).den_nz
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [(eventually_all_finset (Finset.range N)).2 fun d _ => avoid d] with n hn
  exact le_of_not_gt fun hlt => hn (q n).den (Finset.mem_range.2 hlt) rfl

noncomputable def rounded (n : ℕ) : ℕ := (round (Real.exp n)).toNat

private theorem one_le_exp_nat (n : ℕ) : 1 ≤ Real.exp (n : ℝ) :=
  Real.one_le_exp (Nat.cast_nonneg n)

private theorem round_exp_pos (n : ℕ) : 0 < round (Real.exp n) := by
  have h : (0 : ℝ) < (round (Real.exp n) : ℝ) := by
    linarith [one_le_exp_nat n, sub_half_lt_round (Real.exp (n : ℝ))]
  exact_mod_cast h

theorem rounded_int (n : ℕ) : (rounded n : ℤ) = round (Real.exp n) :=
  (Int.eq_natCast_toNat.mpr (round_exp_pos n).le).symm

theorem rounded_pos (n : ℕ) : 0 < rounded n := by
  have h := round_exp_pos n
  rw [← rounded_int] at h
  exact_mod_cast h

private theorem rounded_real (n : ℕ) : (rounded n : ℝ) = (round (Real.exp n) : ℝ) := by
  exact_mod_cast rounded_int n

theorem rounded_le (n : ℕ) : (rounded n : ℝ) ≤ 2 * Real.exp n := by
  rw [rounded_real]
  linarith [one_le_exp_nat n, round_le_add_half (Real.exp (n : ℝ))]

noncomputable def ratio (n : ℕ) : ℚ := (rounded (n + 1) : ℚ) / rounded n

private theorem rounded_div_exp_tendsto :
    Tendsto (fun n : ℕ => (rounded n : ℝ) / Real.exp n) atTop (𝓝 1) := by
  have hexp : Tendsto (fun n : ℕ => Real.exp n) atTop atTop :=
    Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have hhalf : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / Real.exp n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hexp
  have hl : Tendsto (fun n : ℕ => 1 - (1 / 2 : ℝ) / Real.exp n) atTop (𝓝 1) := by
    simpa using hhalf.const_sub 1
  have hu : Tendsto (fun n : ℕ => 1 + (1 / 2 : ℝ) / Real.exp n) atTop (𝓝 1) := by
    simpa using hhalf.const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro n
    have h := div_le_div_of_nonneg_right (sub_half_lt_round (Real.exp (n : ℝ))).le
      (Real.exp_pos (n : ℝ)).le
    simpa only [rounded_real, sub_div, div_self (Real.exp_ne_zero (n : ℝ))] using h
  · intro n
    have h := div_le_div_of_nonneg_right (round_le_add_half (Real.exp (n : ℝ)))
      (Real.exp_pos (n : ℝ)).le
    simpa only [rounded_real, add_div, div_self (Real.exp_ne_zero (n : ℝ))] using h

theorem ratio_tendsto : Tendsto (fun n => (ratio n : ℝ)) atTop (𝓝 (Real.exp 1)) := by
  have h := rounded_div_exp_tendsto
  have hs : Tendsto (fun n : ℕ => (rounded (n + 1) : ℝ) / Real.exp ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 1) :=
    h.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto
      (fun n : ℕ => (rounded (n + 1) : ℝ) / Real.exp ((n + 1 : ℕ) : ℝ) /
        ((rounded n : ℝ) / Real.exp n) * Real.exp 1) atTop (𝓝 (Real.exp 1)) := by
    simpa only [Pi.div_apply, one_div, inv_one, one_mul] using
      (hs.div h one_ne_zero).mul_const (Real.exp 1)
  refine ht.congr fun n => ?_
  have hn : (rounded n : ℝ) ≠ 0 := by exact_mod_cast (rounded_pos n).ne'
  simp only [ratio, Rat.cast_div, Rat.cast_natCast, Nat.cast_add, Nat.cast_one, Real.exp_add]
  field_simp [hn, Real.exp_ne_zero]

theorem ratio_den_tendsto (h : Irrational (Real.exp 1)) :
    Tendsto (fun n => (ratio n).den) atTop atTop :=
  den_tendsto_of_irrational ratio_tendsto h

end BlockGap
