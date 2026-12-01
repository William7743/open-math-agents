import Mathlib

namespace GreenExponent

open Filter

/-- Absorb a fixed coefficient by a positive power before taking cube roots. -/
theorem eventually_invert (ε : ℝ) (he : 0 < ε) (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (n : ℝ) ^ (2 : ℕ) ≤ 3 * C * (m : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (2 * ε) →
        (n : ℝ) ^ (2 / 3 - ε) ≤ (m : ℝ) := by
  have htendsto : Tendsto (fun n : ℕ => (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_atTop.1 htendsto) (3 * C)] with n hlarge m hcount
  have hn : n ≠ 0 := by
    rintro rfl
    simp only [Nat.cast_zero, Real.zero_rpow he.ne'] at hlarge
    linarith
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hcount' : (n : ℝ) ^ (2 : ℕ) ≤ (m : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (3 * ε) := by
    calc
      _ ≤ 3 * C * (m : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (2 * ε) := hcount
      _ ≤ (n : ℝ) ^ ε * (m : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (2 * ε) := by gcongr
      _ = (m : ℝ) ^ (3 : ℕ) * ((n : ℝ) ^ ε * (n : ℝ) ^ (2 * ε)) := by ring
      _ = _ := by rw [← Real.rpow_add hnpos, show ε + 2 * ε = 3 * ε by ring]
  have hidentity :
      ((n : ℝ) ^ (2 / 3 - ε)) ^ (3 : ℕ) * (n : ℝ) ^ (3 * ε) = (n : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_mul_natCast hnpos.le, ← Real.rpow_add hnpos, ← Real.rpow_two]
    congr 1
    push_cast
    ring
  rw [← hidentity] at hcount'
  have hcubes := le_of_mul_le_mul_right hcount' (Real.rpow_pos_of_pos hnpos _)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide)).mp hcubes

end GreenExponent
