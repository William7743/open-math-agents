import Mathlib

namespace Radix

/-- Dividing by a power of the base and reducing modulo the base extracts the
corresponding digit of a finite base-`b` expansion. -/
theorem sum_range_div_pow_mod {b N : ℕ} (hb : 2 ≤ b) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < b) {n : ℕ} (hn : n < N) :
    (∑ i ∈ Finset.range N, f i * b ^ i) / b ^ n % b = f n := by
  induction N generalizing f n with
  | zero => exact (Nat.not_lt_zero n hn).elim
  | succ N ih =>
    have hzero : f 0 < b := hf 0 (Nat.zero_lt_succ N)
    have hsum :
        (∑ i ∈ Finset.range (N + 1), f i * b ^ i) =
          (∑ i ∈ Finset.range N, f (i + 1) * b ^ i) * b + f 0 := by
      rw [Finset.sum_range_succ', Finset.sum_mul]
      simp only [pow_succ, mul_assoc, pow_zero, mul_one]
    cases n with
    | zero =>
      rw [hsum, pow_zero, Nat.div_one, Nat.mul_add_mod_of_lt hzero]
    | succ n =>
      have hbpos : 0 < b := Nat.lt_of_lt_of_le (by decide : 0 < 2) hb
      rw [hsum, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_comm _ (f 0),
        Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt hzero, Nat.zero_add]
      exact ih (fun i => f (i + 1)) (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))
        (Nat.succ_lt_succ_iff.mp hn)

end Radix

#print axioms Radix.sum_range_div_pow_mod
