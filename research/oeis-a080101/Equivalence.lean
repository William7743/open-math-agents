import Reduction
import TripleCriterion

open OeisA80101
namespace PrimeGapEquivalence
open OMA.R_OeisA80101_conjecture_R1_H2_R1

theorem converse (h : OMA.R_OeisA80101_conjecture_R1.H2) : H1 ∧ H2 := by
  have hc : ∀ i ≥ 100000, (primePowGap i).card ≤ 2 := by
    intro i hi
    simpa only [OeisA80101.a, Nat.succ_ne_zero, if_false, Nat.succ_sub_one] using
      h (i+1) (by omega)
  constructor
  · intro j hcut
    let P := Nat.nth Nat.Prime
    have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have prop (i : ℕ) : CompositePrimePow ((P i)^2) :=
      ⟨(isPrimePow_nat_iff _).mpr
        ⟨P i,2,Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i,by decide,rfl⟩,
        Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)⟩
    exact (tail_card_le_two_iff_triple 100000).mp hc _ _ _ hcut
      (Nat.pow_lt_pow_left (mono (by omega : j < j+1)) (by decide))
      (Nat.pow_lt_pow_left (mono (by omega : j+1 < j+2)) (by decide))
      (prop j) (prop (j+1)) (prop (j+2))
  · intro j hcut _
    exact (tail_card_le_two_iff_consecutive_triple 100000).mp hc j hcut

theorem equivalent : OMA.R_OeisA80101_conjecture_R1.H2 ↔ H1 ∧ H2 :=
  ⟨converse, fun h => OMA.R_OeisA80101_conjecture_R1_H2_R1.main h.1 h.2⟩

end PrimeGapEquivalence
#print axioms PrimeGapEquivalence.equivalent
#print axioms OMA.R_OeisA80101_conjecture_R1_H2_R1.main
