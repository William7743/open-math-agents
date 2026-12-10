import Mathlib.Data.Rat.Lemmas

namespace BlockGap

theorem denominator_power_dvd (u : ℕ → ℕ) (r : ℕ) (hpos : ∀ j, 0 < u j)
    (hdet : ∀ j, j + 2 ≤ r → u j * u (j + 2) = u (j + 1)^2) :
    (((u 1 : ℚ) / (u 0 : ℚ)).den)^r ∣ u 0 := by
  let q : ℚ := (u 1 : ℚ) / (u 0 : ℚ)
  have hne (j : ℕ) : (u j : ℚ) ≠ 0 := by
    exact_mod_cast (hpos j).ne'
  have hratio (j : ℕ) (hj : j + 1 ≤ r) : (u (j + 1) : ℚ) / u j = q := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← ih (by omega)]
      apply (div_eq_div_iff (hne _) (hne _)).2
      rw [← sq, mul_comm]
      exact_mod_cast hdet j hj
  have hpow (j : ℕ) (hj : j ≤ r) : (u j : ℚ) = q ^ j * u 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs := (div_eq_iff (hne j)).1 (hratio j hj)
      rw [hs, ih (by omega), pow_succ']
      exact (mul_assoc _ _ _).symm
  have hquot : q ^ r = (u r : ℚ) / u 0 := (eq_div_iff (hne 0)).2 (hpow r le_rfl).symm
  have hdvd := Int.natCast_dvd_natCast.mp (Rat.den_dvd (u r : ℤ) (u 0 : ℤ))
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, ← hquot, Rat.den_pow] at hdvd
  exact hdvd

end BlockGap
