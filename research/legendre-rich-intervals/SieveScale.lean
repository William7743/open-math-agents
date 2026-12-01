import Mathlib

namespace SieveScale

/-- A dyadic sieve level with a logarithmic lower bound and a controlled sixth-power error. -/
theorem explicit_level {c : ℝ} (hc : 0 < c) (H : ℕ) (hH : 2 ^ 24 ≤ H) :
    ∃ R : ℕ, 2 ≤ R ∧ R ≤ H ∧ ∀ M t : ℝ, 1 ≤ M →
      c * Real.log (R : ℝ) ≤ M → 0 ≤ t →
      t * M ^ 2 ≤ (H : ℝ) * M + 2 * ((R : ℝ) + 1) ^ 6 →
      t ≤ (48 / c) * (H : ℝ) / Real.log (H : ℝ) := by
  have hHone : 1 < H := lt_of_lt_of_le (by decide) hH
  have hHne : H ≠ 0 := by omega
  let k := Nat.log 2 H / 12
  let R : ℕ := 2 ^ k
  have hlog24 : 24 ≤ Nat.log 2 H :=
    (Nat.le_log_iff_pow_le (by decide) hHne).2 hH
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hk_lower : 12 * k ≤ Nat.log 2 H := by dsimp [k]; omega
  have hk_upper : Nat.log 2 H + 1 ≤ 24 * k := by dsimp [k] at *; omega
  have hR4 : 4 ≤ R := by
    change 2 ^ 2 ≤ 2 ^ k
    gcongr; norm_num
  have hRp : R ^ 12 ≤ H := by
    calc
      R ^ 12 = 2 ^ (12 * k) := by
        change ((2 : ℕ) ^ k) ^ 12 = _
        rw [← pow_mul, Nat.mul_comm k]
      _ ≤ 2 ^ Nat.log 2 H := by gcongr; norm_num
      _ ≤ H := Nat.pow_log_le_self 2 hHne
  have hRH : R ≤ H := by
    calc
      R = R ^ 1 := by simp
      _ ≤ R ^ 12 := by gcongr <;> omega
      _ ≤ H := hRp
  have hHupper : H ≤ R ^ 24 := by
    calc
      H ≤ 2 ^ (Nat.log 2 H + 1) := (Nat.lt_pow_succ_log_self (by decide) H).le
      _ ≤ 2 ^ (24 * k) := by gcongr; norm_num
      _ = R ^ 24 := by
        change _ = ((2 : ℕ) ^ k) ^ 24
        rw [← pow_mul, Nat.mul_comm k]
  have hlog : Real.log (H : ℝ) ≤ 24 * Real.log (R : ℝ) := by
    have hHpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hupper : (H : ℝ) ≤ (R : ℝ) ^ 24 := by exact_mod_cast hHupper
    have h := Real.log_le_log hHpos hupper
    rwa [Real.log_pow] at h
  have hlogpos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast hHone)
  have hR4real : 4 ≤ (R : ℝ) := by exact_mod_cast hR4
  have herr : 2 * ((R : ℝ) + 1) ^ 6 ≤ (H : ℝ) := by
    have hR6 : 128 ≤ (R : ℝ) ^ 6 := by
      calc
        (128 : ℝ) ≤ (4 : ℝ) ^ 6 := by norm_num
        _ ≤ (R : ℝ) ^ 6 := by gcongr
    calc
      2 * ((R : ℝ) + 1) ^ 6 ≤ 2 * (2 * (R : ℝ)) ^ 6 := by gcongr; linarith
      _ = 128 * (R : ℝ) ^ 6 := by ring
      _ ≤ (R : ℝ) ^ 6 * (R : ℝ) ^ 6 := by gcongr
      _ = (R : ℝ) ^ 12 := by ring
      _ ≤ H := by exact_mod_cast hRp
  refine ⟨R, by omega, hRH, ?_⟩
  intro M t hM hMlog ht hbound
  have hMpos : 0 < M := by linarith
  have hTM : t * M ≤ 2 * (H : ℝ) := by
    have hHH : (H : ℝ) ≤ (H : ℝ) * M := by
      simpa using mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg (α := ℝ) H)
    apply (mul_le_mul_iff_of_pos_right hMpos).1
    calc
      t * M * M = t * M ^ 2 := by ring
      _ ≤ (H : ℝ) * M + 2 * ((R : ℝ) + 1) ^ 6 := hbound
      _ ≤ (H : ℝ) * M + H := by gcongr
      _ ≤ 2 * (H : ℝ) * M := by linarith
  have hclog : c * Real.log (H : ℝ) ≤ 24 * M := by
    calc
      c * Real.log (H : ℝ) ≤ c * (24 * Real.log (R : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog hc.le
      _ = 24 * (c * Real.log (R : ℝ)) := by ring
      _ ≤ 24 * M := by gcongr
  apply (le_div_iff₀ hlogpos).2
  calc
    t * Real.log (H : ℝ) ≤ 24 * (t * M) / c := by
      apply (le_div_iff₀ hc).2
      calc
        t * Real.log (H : ℝ) * c = t * (c * Real.log (H : ℝ)) := by ring
        _ ≤ t * (24 * M) := mul_le_mul_of_nonneg_left hclog ht
        _ = 24 * (t * M) := by ring
    _ ≤ 24 * (2 * (H : ℝ)) / c := by gcongr
    _ = 48 / c * (H : ℝ) := by ring

/-- The sieve level estimate in eventual-bound form. -/
theorem exists_level {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ H : ℕ, N ≤ H →
      ∃ R : ℕ, 2 ≤ R ∧ R ≤ H ∧ ∀ M t : ℝ, 1 ≤ M →
        c * Real.log (R : ℝ) ≤ M → 0 ≤ t →
        t * M ^ 2 ≤ (H : ℝ) * M + 2 * ((R : ℝ) + 1) ^ 6 →
        t ≤ C * (H : ℝ) / Real.log (H : ℝ) := by
  exact ⟨48 / c, by positivity, 2 ^ 24, fun H hH => explicit_level hc H hH⟩

end SieveScale
