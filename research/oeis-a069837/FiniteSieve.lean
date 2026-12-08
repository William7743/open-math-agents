import DigitBlocks
import Residues
import Mathlib.Data.Nat.Factorization.Basic

namespace DigitBlocks

/-- Beyond an explicit length, the two digits 2 and 3 suffice to attain any
residue modulo a number coprime to ten, even with the units digit fixed. -/
theorem exists_residue (m r n : ℕ) (hm : 0 < m) (hc : Nat.Coprime 10 m)
    (hn : (m-1)*m.totient < n) :
    ∃ N : ℕ, (Nat.digits 10 N).length = n ∧
      (∀ d ∈ Nat.digits 10 N, d = 2 ∨ d = 3) ∧ N % 10 = 3 ∧ N ≡ r [MOD m] := by
  obtain ⟨k, hk, hres⟩ := choose_flips m (base n) r hm hc
  have hkt := Nat.mul_le_mul_right m.totient (show k ≤ m-1 by omega)
  obtain ⟨N, hlen, hdigits, hlast, hN⟩ :=
    exists_number n m.totient k (by omega) (Nat.totient_pos.mpr hm) (hkt.trans_lt hn)
  exact ⟨N, hlen, hdigits, hlast, hN ▸ hres⟩

/-- No fixed finite collection of primes covers all admissible words of any
sufficiently large length. -/
theorem avoids_finite_primes (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ B : ℕ, ∀ n > B, ∃ N : ℕ, (Nat.digits 10 N).length = n ∧
      (∀ d ∈ Nat.digits 10 N, d = 2 ∨ d = 3) ∧ N % 10 = 3 ∧ ∀ p ∈ S, ¬ p ∣ N := by
  let T := S.filter (fun p => Nat.Coprime 10 p)
  let m := ∏ p ∈ T, p
  have hm : 0 < m := Finset.prod_pos fun p hp => (hS p (Finset.mem_filter.mp hp).1).pos
  have hc : Nat.Coprime 10 m := Nat.coprime_prod_right_iff.mpr fun p hp => (Finset.mem_filter.mp hp).2
  refine ⟨(m-1)*m.totient, fun n hn => ?_⟩
  obtain ⟨N, hl, hd, hu, hr⟩ := exists_residue m 1 n hm hc hn
  refine ⟨N, hl, hd, hu, fun p hp hdiv => ?_⟩
  by_cases cop : Nat.Coprime 10 p
  · have hpm : p ∣ m := Finset.dvd_prod_of_mem (fun a => a) (Finset.mem_filter.mpr ⟨hp,cop⟩ : p ∈ T)
    exact (hS p hp).not_dvd_one ((hr.dvd_iff hpm).mp hdiv)
  · have hp10 : p ∣ 10 := by
      by_contra h
      exact cop (((hS p hp).coprime_iff_not_dvd.mpr h).symm)
    have hlast : N ≡ 3 [MOD 10] := hu
    have hp3 := (hlast.dvd_iff hp10).mp hdiv
    have hp1 := Nat.dvd_gcd hp10 hp3
    exact (hS p hp).not_dvd_one (by simpa using hp1)

end DigitBlocks
#print axioms DigitBlocks.exists_residue
#print axioms DigitBlocks.avoids_finite_primes
