import TripleCriterion
import Mathlib.Algebra.Order.Ring.Nat

namespace OeisA80101

/-- The sequence has nonempty gaps arbitrarily far out: use the square of an
already large prime, then locate the consecutive primes on either side. -/
theorem exists_nonempty_gap_after (B : ℕ) : ∃ i ≥ B, (primePowGap i).Nonempty := by
  have inf := Nat.infinite_setOfPred_prime
  let p := Nat.nth Nat.Prime B
  have hp : p.Prime := Nat.nth_mem_of_infinite inf B
  let x := p^2
  have above : p < x := by
    change p < p^2
    simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
  have composite : ¬ x.Prime := Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)
  let n := Nat.count Nat.Prime x
  have hBn : B < n := (Nat.lt_nth_iff_count_lt inf).mpr above
  have lower : Nat.nth Nat.Prime (n-1) < x :=
    (Nat.lt_nth_iff_count_lt inf).mp (show n-1 < n by omega)
  have upper : x < Nat.nth Nat.Prime n := (Nat.le_nth_count inf x).lt_of_ne
    fun h => composite (h.symm ▸ Nat.nth_mem_of_infinite inf n)
  refine ⟨n-1,by omega,x,Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨lower,?_⟩,?_⟩⟩
  · simpa only [show n-1+1=n by omega] using upper
  · exact (isPrimePow_nat_iff _).mpr ⟨p,2,hp,by decide,rfl⟩

end OeisA80101
#print axioms OeisA80101.exists_nonempty_gap_after
