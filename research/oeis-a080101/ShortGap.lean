import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace OeisA80101

private theorem four_dvd_even_primePow {x : ℕ} (hx : 2 < x)
    (heven : 2 ∣ x) (hpow : IsPrimePow x) : 4 ∣ x := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff x).mp hpow
  have hp2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow heven)
  subst p
  have hk2 : 2 ≤ k := by
    have hk1 : k ≠ 1 := by
      rintro rfl
      simp at hx
    omega
  change 2 ^ 2 ∣ 2 ^ k
  exact pow_dvd_pow 2 hk2

/-- The right endpoint can be arbitrary if the odd left endpoint is at least three. -/
theorem card_primePow_le_two_of_odd_short_interval {p q : ℕ}
    (hp : 3 ≤ p) (hodd : p % 2 = 1) (hq : q ≤ p + 4) :
    ((Finset.Ioo p q).filter IsPrimePow).card ≤ 2 := by
  have filtered_card (a b : ℕ)
      (h : ∀ x ∈ (Finset.Ioo p q).filter IsPrimePow, x = a ∨ x = b) :
      ((Finset.Ioo p q).filter IsPrimePow).card ≤ 2 := by
    have hs : (Finset.Ioo p q).filter IsPrimePow ⊆ {a, b} := by
      intro x hx
      simpa using h x hx
    exact (Finset.card_le_card hs).trans Finset.card_le_two
  by_cases h4 : 4 ∣ p + 1
  · apply filtered_card (p + 1) (p + 2)
    intro x hx
    obtain ⟨bounds, hpow⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp bounds
    have hne : x ≠ p + 3 := by
      rintro rfl
      have h4' : 4 ∣ p + 3 := four_dvd_even_primePow (by omega) (by omega) hpow
      omega
    omega
  · apply filtered_card (p + 2) (p + 3)
    intro x hx
    obtain ⟨bounds, hpow⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp bounds
    have hne : x ≠ p + 1 := by
      rintro rfl
      exact h4 (four_dvd_even_primePow (by omega) (by omega) hpow)
    omega

/-- A gap of width at most four between consecutive primes contains at most two prime powers. -/
theorem card_primePow_le_two_of_short_gap (i : ℕ)
    (hgap : Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime i + 4) :
    ((Finset.Ioo (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime (i + 1))).filter
      IsPrimePow).card ≤ 2 := by
  rcases i with _ | i
  · rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
    decide
  · have hp : (Nat.nth Nat.Prime (i + 1)).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    have hlt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.zero_lt_succ i)
    rw [Nat.nth_prime_zero_eq_two] at hlt
    exact card_primePow_le_two_of_odd_short_interval hlt
      (hp.eq_two_or_odd.resolve_left (ne_of_gt hlt)) hgap

/-- The same bound with the indices in the positive branch of `OeisA80101.a`. -/
theorem card_primePow_le_two_of_short_gap_one_based {n : ℕ} (hn : n ≠ 0)
    (hgap : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n - 1) + 4) :
    ((Finset.Ioo (Nat.nth Nat.Prime (n - 1)) (Nat.nth Nat.Prime n)).filter
      IsPrimePow).card ≤ 2 := by
  rcases n with _ | n
  · exact (hn rfl).elim
  · exact card_primePow_le_two_of_short_gap n hgap

end OeisA80101

#print axioms OeisA80101.card_primePow_le_two_of_short_gap_one_based
