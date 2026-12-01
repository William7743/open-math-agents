import Mathlib

/-! Absorbing a base-two logarithmic factor into a positive power. -/

namespace GreenLogLoss

open Filter

/-- The base-two natural logarithm plus one is eventually bounded by every positive power. -/
theorem eventually_log_card_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ δ := by
  have hlog₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ (Real.log 2 / 2) * ‖x ^ δ‖ :=
    (isLittleO_log_rpow_atTop hδ).def (by positivity)
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp hcast
  filter_upwards [hcast.eventually hlog, hpow.eventually (eventually_ge_atTop (2 : ℝ)),
    eventually_ge_atTop (1 : ℕ)] with n hlogn hlarge hn
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_nonneg := Real.log_nonneg hn'
  have hlog_norm : Real.log (n : ℝ) ≤ (Real.log 2 / 2) * (n : ℝ) ^ δ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlog_nonneg,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) δ)] using hlogn
  have hfloor : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    have hlogb : 0 ≤ Real.logb ((2 : ℕ) : ℝ) (n : ℝ) :=
      div_nonneg hlog_nonneg hlog₂.le
    have h := Nat.floor_le hlogb
    rw [Real.natFloor_logb_natCast] at h
    exact h
  have hhalf : Real.log (n : ℝ) / Real.log 2 ≤ (n : ℝ) ^ δ / 2 := by
    apply (div_le_iff₀ hlog₂).2
    calc
      _ ≤ (Real.log 2 / 2) * (n : ℝ) ^ δ := hlog_norm
      _ = _ := by ring
  change (2 : ℝ) ≤ (n : ℝ) ^ δ at hlarge
  rw [Nat.cast_add, Nat.cast_one]
  linarith [hfloor.trans hhalf]

/-- A logarithmic factor in a lower bound can be absorbed by spending half of the exponent loss. -/
theorem eventually_rpow_le_of_le_log_mul (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (n : ℝ) ^ (1 - ε / 2) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * (m : ℝ) →
      (n : ℝ) ^ (1 - ε) ≤ (m : ℝ) := by
  filter_upwards [eventually_log_card_le_rpow (ε / 2) (by positivity),
    eventually_gt_atTop (0 : ℕ)] with n hlog hn
  intro m hm
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h := hm.trans (mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg m))
  have hrpow : (n : ℝ) ^ (1 - ε / 2) = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 - ε) := by
    rw [← Real.rpow_add hnpos, show ε / 2 + (1 - ε) = 1 - ε / 2 by ring]
  rw [hrpow] at h
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hnpos (ε / 2))).mp h

end GreenLogLoss

#print axioms GreenLogLoss.eventually_log_card_le_rpow
#print axioms GreenLogLoss.eventually_rpow_le_of_le_log_mul
