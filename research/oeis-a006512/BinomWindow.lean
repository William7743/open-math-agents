/-
Adapted from Mathlib.NumberTheory.Bertrand, particularly
centralBinom_le_of_no_bertrand_prime.
Copyright (c) 2020 Patrick Stevens. All rights reserved.
Released under Apache 2.0 license as described in Mathlib's LICENSE.
Original authors: Patrick Stevens, Bolton Bailey.
-/
import Mathlib.NumberTheory.Bertrand

namespace ShiftedSieve

open Nat

/-- The contribution to the central binomial coefficient from the upper half
of the prime window is bounded in terms of its prime count. -/
theorem centralBinom_le_count (m : ℕ) (hm : 2 < m) :
    m.centralBinom ≤ (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) *
      (2 * m) ^ (((Finset.Ioc m (2 * m)).filter Nat.Prime).card) := by
  have hmpos : 0 < m := by omega
  have hbase : 1 ≤ 2 * m := by omega
  let f (x : ℕ) := x ^ m.centralBinom.factorization x
  let S := (Finset.range (2 * m / 3 + 1)).filter Nat.Prime
  let P := (Finset.range (2 * m + 1)).filter Nat.Prime
  have hP : ∏ x ∈ P, f x = m.centralBinom := by
    refine Eq.trans ?_ m.prod_pow_factorization_centralBinom
    refine Finset.prod_filter_of_ne fun p _ h => ?_
    contrapose h
    simp [f, factorization_eq_zero_of_not_prime m.centralBinom h]
  have hsmall : ∏ x ∈ P.filter (· ≤ m), f x = ∏ x ∈ S, f x := by
    symm
    apply Finset.prod_subset
    · intro x hx
      obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_range] at hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩, by omega⟩
    · intro x hx hn
      obtain ⟨hx, hxm⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hp⟩ := Finset.mem_filter.mp hx
      have hcut : 2 * m < 3 * x := by
        have hx' : ¬ x < 2 * m / 3 + 1 := fun hh =>
          hn (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh, hp⟩)
        omega
      simp [f, factorization_centralBinom_of_two_mul_self_lt_three_mul hm hxm hcut]
  have hwindow : P.filter (fun x => ¬ x ≤ m) = (Finset.Ioc m (2 * m)).filter Nat.Prime := by
    ext x
    simp only [P, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hx, hp⟩, hm_lt⟩
      exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨hm_lt, hx⟩, hp⟩
      exact ⟨⟨by omega, hp⟩, by omega⟩
  rw [← hP, ← Finset.prod_filter_mul_prod_filter_not P (· ≤ m), hsmall, hwindow]
  apply mul_le_mul'
  · rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ sqrt (2 * m))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * m)).trans ?_
      · exact pow_factorization_choose_le (mul_pos two_pos hmpos)
      have hcard : (Finset.Icc 1 (sqrt (2 * m))).card = sqrt (2 * m) := by
        rw [card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ hbase ((Finset.card_le_card fun x hx => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * m / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p _ => pow_factorization_choose_le (mul_pos two_pos hmpos)

end ShiftedSieve

#print axioms ShiftedSieve.centralBinom_le_count
