import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace ShiftedSieve

/-- Compare the real logarithm at the analytic scale with the binary length
used in the upstream natural-number inequality. -/
theorem log_fifth_le_binaryLength {z : ℕ} (hz : 2 ≤ z) :
    Real.log ((z : ℝ)^5) ≤ 5 * ((Nat.log 2 (z+1) + 1 : ℕ) : ℝ) := by
  let L := Nat.log 2 (z+1)+1
  have hnat : z ≤ 2^L := (Nat.le_succ z).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (z+1)).le
  have hre : (z : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast hnat
  have hpos : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hlog := Real.log_le_log hpos hre
  rw [Real.log_pow] at hlog
  have htwo : Real.log 2 ≤ 1 := by exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans (by norm_num)
  have hL : 0 ≤ (L : ℝ) := by positivity
  rw [Real.log_pow]
  change (5:ℝ) * Real.log z ≤ 5 * (L : ℝ)
  nlinarith [mul_le_mul_of_nonneg_left htwo hL]

theorem binaryLength_mul_log_two_le {z : ℕ} (hz : 2 ≤ z) :
    ((Nat.log 2 (z+1)+1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((z : ℝ)^5) := by
  have hnat := Nat.pow_log_le_self 2 (Nat.succ_ne_zero z)
  have hre : (2 : ℝ)^(Nat.log 2 (z+1)) ≤ (z+1 : ℕ) := by exact_mod_cast hnat
  have h := Real.log_le_log (by positivity) hre
  rw [Real.log_pow] at h
  have hnat2 : z+1 ≤ z^2 := by nlinarith
  have hre2 : ((z+1 : ℕ) : ℝ) ≤ (z:ℝ)^2 := by exact_mod_cast hnat2
  have h2 := Real.log_le_log (by positivity) hre2
  rw [Real.log_pow] at h2
  have h3 := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ z by exact_mod_cast hz)
  have h4 := Real.log_nonneg (show (1:ℝ) ≤ z by exact_mod_cast (show 1 ≤ z by omega))
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  norm_num at *
  linarith

/-- Converting the constants and logarithm bases preserves an eventual
positive lower bound, for any natural count C(z). -/
theorem lowerBound_iff (C : ℕ → ℕ) :
    (∃ a z₀ : ℕ, 0 < a ∧ ∀ z ≥ z₀,
      z^5 ≤ a * (Nat.log 2 (z+1)+1)^2 * C z) ↔
    (∃ K : ℝ, 0 < K ∧ ∃ z₀ : ℕ, ∀ z ≥ z₀,
      (z:ℝ)^5 ≤ K * (Real.log ((z:ℝ)^5))^2 * (C z : ℝ)) := by
  constructor
  · rintro ⟨a,b,ha,H⟩
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨a / (Real.log 2)^2, by positivity, max b 2, ?_⟩
    intro z hz
    have h2 : 2 ≤ z := (le_max_right ..).trans hz
    let L := Nat.log 2 (z+1)+1
    have h := binaryLength_mul_log_two_le h2
    have hsq : ((L:ℝ)*Real.log 2)^2 ≤ (Real.log ((z:ℝ)^5))^2 :=
      pow_le_pow_left₀ (by positivity) h 2
    have he : (z:ℝ)^5 ≤ (a:ℝ)*(L:ℝ)^2*(C z:ℝ) := by
      exact_mod_cast H z ((le_max_left ..).trans hz)
    calc
      _ ≤ (a:ℝ)*(L:ℝ)^2*(C z:ℝ) := he
      _ = (a / (Real.log 2)^2) * ((L:ℝ)*Real.log 2)^2 * (C z:ℝ) := by field_simp
      _ ≤ _ := by gcongr
  · rintro ⟨K,hK,b,H⟩
    obtain ⟨a,ha⟩ := exists_nat_gt (25*K)
    refine ⟨a, max b 2, by exact_mod_cast (show 0 < (a:ℝ) by linarith), ?_⟩
    intro z hz
    have h2 : 2 ≤ z := (le_max_right ..).trans hz
    let L := Nat.log 2 (z+1)+1
    have hpos : 0 ≤ Real.log ((z:ℝ)^5) :=
      Real.log_nonneg (one_le_pow₀ (by exact_mod_cast (show 1 ≤ z by omega)) )
    have hsq : (Real.log ((z:ℝ)^5))^2 ≤ (5*(L:ℝ))^2 :=
      pow_le_pow_left₀ hpos (log_fifth_le_binaryLength h2) 2
    have goal : (z:ℝ)^5 ≤ (a:ℝ)*(L:ℝ)^2*(C z:ℝ) := calc
      _ ≤ K*(Real.log ((z:ℝ)^5))^2*(C z:ℝ) := H z ((le_max_left ..).trans hz)
      _ ≤ K*(5*(L:ℝ))^2*(C z:ℝ) := by gcongr
      _ = (25*K)*(L:ℝ)^2*(C z:ℝ) := by ring
      _ ≤ _ := by gcongr
    exact_mod_cast goal

end ShiftedSieve
#print axioms ShiftedSieve.lowerBound_iff
