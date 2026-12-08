import Absorb
import BinomWindow
import Mathlib.Data.Nat.Log

namespace ShiftedSieve

open Finset Filter

/-- The elementary Chebyshev lower bound for the dyadic window, deduced from
the central binomial coefficient while retaining its large prime factors. -/
theorem dyadic_primes_of_ge (m : ℕ) (hm : 2^24 ≤ m) :
    m ≤ 12 * (Nat.log 2 (2*m)+1) * ((Ioc m (2*m)).filter Nat.Prime).card := by
  apply dyadic_absorb_of_ge (fun j => ((Ioc j (2*j)).filter Nat.Prime).card) hm
  exact (Nat.four_pow_lt_mul_centralBinom m (by omega)).trans_le
    (Nat.mul_le_mul_left m (centralBinom_le_count m (by omega)))

/-- The power window with the exact endpoints and numerical constants. -/
theorem fifth_window_prime_count_of_33 (z : ℕ) (hz : 33 ≤ z) :
    z^5 ≤ 216*(Nat.log 2 (z+1)+1)*
      ((Ioc (z^5/2-2) (z^5-2)).filter Nat.Prime).card := by
  let m := z^5/2-1
  let L := Nat.log 2 (z+1)+1
  have hzpos : 0 < z := by omega
  have hzp : z ≤ z^5 := by simpa using Nat.pow_le_pow_right hzpos (show 1 ≤ 5 by decide)
  have high : 33^5 ≤ z^5 := Nat.pow_le_pow_left hz 5
  have hm : 2^24 ≤ m := by dsimp [m]; omega
  have hx : z^5 ≤ 3*m := by dsimp [m]; omega
  have hin : ((Ioc m (2*m)).filter Nat.Prime) ⊆ ((Ioc (z^5/2-2) (z^5-2)).filter Nat.Prime) := by
    intro p h
    obtain ⟨w,hp⟩ := mem_filter.mp h
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp w
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by dsimp [m] at *; omega, by dsimp [m] at *; omega⟩,hp⟩
  have hzle : z ≤ 2^L := (Nat.le_succ z).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (z+1)).le
  have hmle : 2*m ≤ 2^(L*5) := calc
    _ ≤ z^5 := by dsimp [m]; omega
    _ ≤ (2^L)^5 := Nat.pow_le_pow_left hzle 5
    _ = _ := (pow_mul _ _ _).symm
  have hl := Nat.log_mono_right (b := 2) hmle
  rw [Nat.log_pow (by decide)] at hl
  have hlog : Nat.log 2 (2*m)+1 ≤ 6*L := by dsimp [L] at *; omega
  have hi := dyadic_primes_of_ge m hm
  calc
    z^5 ≤ 3*m := hx
    _ ≤ 3*(12*(Nat.log 2 (2*m)+1)*((Ioc m (2*m)).filter Nat.Prime).card) :=
      Nat.mul_le_mul_left 3 hi
    _ ≤ 3*(12*(6*L)*((Ioc (z^5/2-2) (z^5-2)).filter Nat.Prime).card) := by
      gcongr
    _ = _ := by dsimp [L]; ring

theorem fifth_window_prime_count :
    ∃ c b : ℕ, 0 < c ∧ ∀ z ≥ b, z^5 ≤ c*(Nat.log 2 (z+1)+1)*
      ((Ioc (z^5/2-2) (z^5-2)).filter Nat.Prime).card :=
  ⟨216, 33, by decide, fifth_window_prime_count_of_33⟩

end ShiftedSieve
#print axioms ShiftedSieve.fifth_window_prime_count
