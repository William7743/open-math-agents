import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace ShiftedSieve

open Finset

theorem rough_iff_coprime_factorial {n z : ℕ} (hn : n ≠ 0) :
    (∀ q ∈ n.primeFactors, z < q) ↔ n.Coprime (Nat.factorial z) := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨q, hq, hqn, hqz⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact (Nat.not_lt_of_ge (hq.dvd_factorial.mp hqz)) (h q (hq.mem_primeFactors hqn hn))
  · intro h q hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.lt_of_not_ge fun hle =>
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hp, hd, hp.dvd_factorial.mpr hle⟩ h

theorem roughCount_eq_shiftedPrimeCount (z : ℕ) (hz : 2 ≤ z) :
    ((Ioc (z ^ 5 / 2) (z ^ 5)).filter fun n : ℕ =>
        3 ≤ n ∧ (n - 2).Prime ∧ ∀ q ∈ n.primeFactors, z < q).card =
      ((Ioc (z ^ 5 / 2 - 2) (z ^ 5 - 2)).filter fun p : ℕ =>
        p.Prime ∧ (p + 2).Coprime (Nat.factorial z)).card := by
  have hpow : 32 ≤ z ^ 5 := by
    simpa using Nat.pow_le_pow_left hz 5
  have hlow : 2 ≤ z ^ 5 / 2 := by omega
  refine card_bij' (fun n _ => n - 2) (fun p _ => p + 2) ?_ ?_ ?_ ?_
  · intro n hn
    rcases mem_filter.mp hn with ⟨hi, hn3, hp, hr⟩
    rcases mem_Ioc.mp hi with ⟨hl, hu⟩
    have hs : n - 2 + 2 = n := by omega
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hp, ?_⟩
    rw [hs]
    exact (rough_iff_coprime_factorial (by omega)).mp hr
  · intro p hp
    rcases mem_filter.mp hp with ⟨hi, hp, hc⟩
    rcases mem_Ioc.mp hi with ⟨hl, hu⟩
    have hp2 := hp.two_le
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, by omega, ?_, ?_⟩
    · simpa using hp
    · exact (rough_iff_coprime_factorial (by omega)).mpr hc
  · intro n hn
    have hn3 := (mem_filter.mp hn).2.1
    omega
  · intro p _
    omega

#print axioms rough_iff_coprime_factorial
#print axioms roughCount_eq_shiftedPrimeCount

end ShiftedSieve
