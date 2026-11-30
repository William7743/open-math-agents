import Mathlib

namespace SunMaskPrime

def mask (d count : ℕ) : ℕ :=
  if count = 0 then 0
  else
    let half := count / 2
    let low := mask d half
    let doubled := low ||| (low <<< (d * half))
    if count % 2 = 0 then doubled else doubled ||| (2 ^ (d * (2 * half)))
termination_by count
decreasing_by omega

private theorem shifted (m i j : ℕ) (h : m.testBit j = true) :
    (m <<< i).testBit (i + j) = true := by
  simp [Nat.testBit_shiftLeft, h]

theorem testBit_mask (d count j : ℕ) (hj : j < count) :
    (mask d count).testBit (d * j) = true := by
  induction count using Nat.strong_induction_on generalizing j with
  | h count ih =>
    rw [mask, if_neg (by omega)]
    dsimp only
    let k := count / 2
    change (if count % 2 = 0 then
      mask d k ||| (mask d k <<< (d * k))
      else (mask d k ||| (mask d k <<< (d * k))) ||| 2 ^ (d * (2 * k))).testBit (d * j) = true
    have hk : k < count := by dsimp [k]; omega
    have hbase (hjk : j < 2 * k) :
        (mask d k ||| (mask d k <<< (d * k))).testBit (d * j) = true := by
      rw [Nat.testBit_or]
      by_cases hsmall : j < k
      · simp [ih k hk j hsmall]
      · have hdiff : j - k < k := by omega
        have hindex : d * j = d * k + d * (j - k) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le (by omega : k ≤ j)]
        have hshift := shifted (mask d k) (d * k) (d * (j - k)) (ih k hk _ hdiff)
        rw [← hindex] at hshift
        simp [hshift]
    split
    · apply hbase
      dsimp [k]
      omega
    · rw [Nat.testBit_or]
      by_cases hjk : j < 2 * k
      · simp [hbase hjk]
      · have heq : j = 2 * k := by dsimp [k] at *; omega
        simp [heq, Nat.testBit_two_pow_self]

theorem prime_of_testBit (P N : ℕ)
    (hzero : P.testBit 0 = false) (hone : P.testBit 1 = false)
    (hdisjoint : ∀ d ≤ N.sqrt, d.Prime → P &&& (mask d (N / d + 1) <<< (2 * d)) = 0)
    {x : ℕ} (hx : x ≤ N) (hbit : P.testBit x = true) : x.Prime := by
  have hx2 : 2 ≤ x := by
    by_contra h
    interval_cases x <;> simp_all
  by_contra hnp
  let d := x.minFac
  have hdp : d.Prime := Nat.minFac_prime (by omega)
  have hdq : d ≤ x / d := Nat.minFac_le_div (by omega) hnp
  have hf : d * (x / d) = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hdN : d ≤ N.sqrt := Nat.le_sqrt.mpr (hx.trans' (by
    rw [← hf]
    exact Nat.mul_le_mul_left d hdq))
  have hq2 : 2 ≤ x / d := hdp.two_le.trans hdq
  let j := x / d - 2
  have hdiv : x / d ≤ N / d := Nat.div_le_div_right hx
  have hj : j < N / d + 1 := by dsimp [j]; omega
  have hindex : 2 * d + d * j = x := by
    rw [Nat.mul_comm 2 d, ← Nat.mul_add]
    have hsum : 2 + j = x / d := by dsimp [j]; omega
    rw [hsum, hf]
  have hs := shifted (mask d (N / d + 1)) (2 * d) (d * j) (testBit_mask _ _ _ hj)
  rw [hindex] at hs
  have hh := congrArg (fun m : ℕ => m.testBit x) (hdisjoint d hdN hdp)
  simp [Nat.testBit_and, hbit, hs] at hh

end SunMaskPrime

#print axioms SunMaskPrime.prime_of_testBit
