import Mathlib
open Finset in
lemma signed_sum_eq_difference {A : Type*} [Fintype A] (s : A → ℤˣ) :
    ∑ a, (s a : ℤ) =
      (Nat.card {a // s a = 1} : ℤ) - (Nat.card {a // s a = -1} : ℤ) := by
  classical
  have point (a : A) : (s a : ℤ) =
      (if s a = 1 then 1 else 0) - (if s a = -1 then 1 else 0) := by
    rcases Int.units_eq_one_or (s a) with h | h <;> simp [h]
  simp_rw [point]
  rw [Finset.sum_sub_distrib]
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
