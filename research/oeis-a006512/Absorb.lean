import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

namespace ShiftedSieve

/-- Above binary exponent 24, powers of two dominate the square needed below. -/
private theorem dyadic_square_bound (t : ℕ) :
    (24 * (24 + t + 1))^2 ≤ 2^(24 + t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    have step : (24 * (24 + (t + 1) + 1))^2 ≤
        (24 * (24 + t + 1))^2 * 2 := by
      have he : (24 * (24 + t + 1))^2 * 2 =
          (24 * (24 + (t + 1) + 1))^2 + (576*t^2+27648*t+330624) := by ring
      rw [he]
      omega
    calc
      _ ≤ _ := step
      _ ≤ 2^(24+t)*2 := Nat.mul_le_mul_right 2 ih
      _ = _ := by rw [← pow_succ]; congr 1

/-- The small-prime factor and the leading factor together use at most
one sixth of the dyadic exponent scale once the input is large. -/
theorem dyadic_absorb_of_ge (C : ℕ → ℕ) {m : ℕ} (hm : 2^24 ≤ m)
    (h : 4^m < m * ((2*m)^Nat.sqrt (2*m) * 4^(2*m/3) * (2*m)^(C m))) :
    m ≤ 12 * (Nat.log 2 (2*m)+1) * C m := by
  let k := Nat.log 2 (2*m)
  let s := Nat.sqrt (2*m)
  have hk : 24 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hs : 24 * (k+1) ≤ s := by
    apply Nat.le_sqrt'.mpr
    have hpow := dyadic_square_bound (k-24)
    have he : 24 + (k-24) = k := by omega
    rw [he] at hpow
    exact hpow.trans (Nat.pow_log_le_self 2 (by omega))
  have hsq : s*s ≤ 2*m := Nat.sqrt_le _
  have hs1 : 1 ≤ s := by omega
  have hbudget : 6*((k+1)+(k+1)*s) ≤ m := by
    have hmul := Nat.mul_le_mul_right s hs
    have hmul' := Nat.mul_le_mul_left (k+1) hs1
    nlinarith
  have hbase : 2*m ≤ 2^(k+1) :=
    (Nat.lt_pow_succ_log_self (by decide) (2*m)).le
  have hb0 : m ≤ 2^(k+1) := (show m ≤ 2*m by omega).trans hbase
  have hb1 : (2*m)^s ≤ 2^((k+1)*s) := by
    rw [pow_mul]
    gcongr
  have hb2 : (2*m)^(C m) ≤ 2^((k+1)*C m) := by
    rw [pow_mul]
    gcongr
  have hfour (r : ℕ) : 4^r = (2:ℕ)^(2*r) := by rw [pow_mul]; rfl
  have hupper : m*((2*m)^s*4^(2*m/3)*(2*m)^(C m)) ≤
      2^((k+1)+((k+1)*s+2*(2*m/3)+(k+1)*C m)) := by
    rw [pow_add (2:ℕ) (k+1), pow_add (2:ℕ) ((k+1)*s+2*(2*m/3)),
      pow_add (2:ℕ) ((k+1)*s), ← hfour]
    gcongr
  rw [hfour] at h
  have hexp := (pow_lt_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (h.trans_le hupper)
  have hC : m ≤ 12 * ((k+1)*C m) := by omega
  simpa [k, Nat.mul_assoc] using hC

end ShiftedSieve

#print axioms ShiftedSieve.dyadic_absorb_of_ge
