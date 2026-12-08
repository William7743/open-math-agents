import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Prime.Nth

namespace OeisA80101

theorem nextPrime_le_of_prime {i q : ℕ}
    (hq : Nat.Prime q) (hi : Nat.nth Nat.Prime i < q) :
    Nat.nth Nat.Prime (i + 1) ≤ q := by
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime
  rw [← Nat.nth_count hq] at hi ⊢
  exact hmono.monotone (Nat.succ_le_of_lt (hmono.lt_iff_lt.mp hi))

theorem nextPrime_le_twice (i : ℕ) :
    Nat.nth Nat.Prime (i + 1) ≤ 2 * Nat.nth Nat.Prime i := by
  have hi : Nat.Prime (Nat.nth Nat.Prime i) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i
  obtain ⟨q, hq, hiq, hqBound⟩ :=
    Nat.exists_prime_lt_and_le_two_mul _ hi.ne_zero
  exact (nextPrime_le_of_prime hq hiq).trans hqBound

theorem primePow_gap_exponent_eq {i p a b : ℕ} (hp : Nat.Prime p)
    (ha : Nat.nth Nat.Prime i < p ^ a ∧ p ^ a < Nat.nth Nat.Prime (i + 1))
    (hb : Nat.nth Nat.Prime i < p ^ b ∧ p ^ b < Nat.nth Nat.Prime (i + 1)) :
    a = b := by
  have not_lt (x y : ℕ)
      (hx : Nat.nth Nat.Prime i < p ^ x)
      (hy : p ^ y < Nat.nth Nat.Prime (i + 1)) : ¬ x < y := by
    intro hxy
    have hpow : 2 * p ^ x ≤ p ^ y := calc
      2 * p ^ x ≤ p * p ^ x := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ (x + 1) := (pow_succ' p x).symm
      _ ≤ p ^ y := Nat.pow_le_pow_right hp.pos (Nat.succ_le_of_lt hxy)
    have hbound := nextPrime_le_twice i
    omega
  exact le_antisymm (le_of_not_gt (not_lt b a hb.1 ha.2))
    (le_of_not_gt (not_lt a b ha.1 hb.2))

theorem primePow_gap_base_ne {i p q a b : ℕ} (hp : Nat.Prime p)
    (ha : Nat.nth Nat.Prime i < p ^ a ∧ p ^ a < Nat.nth Nat.Prime (i + 1))
    (hb : Nat.nth Nat.Prime i < q ^ b ∧ q ^ b < Nat.nth Nat.Prime (i + 1))
    (hne : p ^ a ≠ q ^ b) : p ≠ q := by
  rintro rfl
  exact hne (congrArg (fun e => p ^ e) (primePow_gap_exponent_eq hp ha hb))

theorem primePow_gap_exponent_ge_two {i p a : ℕ} (hp : Nat.Prime p)
    (ha : Nat.nth Nat.Prime i < p ^ a ∧ p ^ a < Nat.nth Nat.Prime (i + 1)) :
    2 ≤ a := by
  by_contra! h
  interval_cases a
  · have hi : Nat.Prime (Nat.nth Nat.Prime i) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i
    have hlo := hi.two_le
    simp only [pow_zero] at ha
    omega
  · simp only [pow_one] at ha
    exact (not_lt_of_ge (nextPrime_le_of_prime hp ha.1)) ha.2

end OeisA80101

#print axioms OeisA80101.primePow_gap_base_ne
#print axioms OeisA80101.primePow_gap_exponent_ge_two
