import Mathlib

open scoped BigOperators

namespace TotientEnvelope

/-- Primes that can divide a positive integer with totient `d`. -/
def candidatePrimes (d : ℕ) : Finset ℕ :=
  (Finset.range (d + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ d)

/-- A common multiple of every positive integer with totient `d`. -/
def E (d : ℕ) : ℕ :=
  d * ∏ p ∈ candidatePrimes d, p

theorem E_pos {d : ℕ} (hd : 0 < d) : 0 < E d := by
  unfold E
  exact Nat.mul_pos hd (Finset.prod_pos fun p hp =>
    (Finset.mem_filter.mp hp).2.1.pos)

/-- Every positive integer divides the envelope of its totient. -/
theorem dvd_E_totient {n : ℕ} (hn : 0 < n) : n ∣ E n.totient := by
  have hsub : n.primeFactors ⊆ candidatePrimes n.totient := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime hprime] at hdvd
    have hle := Nat.le_of_dvd (Nat.totient_pos.mpr hn) hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime, hdvd⟩
  have hprod := Finset.prod_dvd_prod_of_subset _ _ id hsub
  unfold E
  refine dvd_trans ?_ (Nat.mul_dvd_mul_left _ hprod)
  change n ∣ n.totient * ∏ p ∈ n.primeFactors, p
  rw [Nat.totient_mul_prod_primeFactors]
  exact dvd_mul_right _ _

/-- The finite fiber of the totient function on positive integers. -/
def fiber (d : ℕ) : Finset ℕ :=
  (E d).divisors.filter (fun x => x.totient = d)

theorem mem_fiber {d x : ℕ} (hd : 0 < d) :
    x ∈ fiber d ↔ 0 < x ∧ x.totient = d := by
  simp only [fiber, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hdiv, hne⟩, htot⟩
    exact ⟨Nat.pos_of_ne_zero fun hx => hne (by simpa [hx] using hdiv), htot⟩
  · rintro ⟨hx, htot⟩
    exact ⟨⟨htot ▸ dvd_E_totient hx, (E_pos hd).ne'⟩, htot⟩

end TotientEnvelope

#print axioms TotientEnvelope.E_pos
#print axioms TotientEnvelope.dvd_E_totient
#print axioms TotientEnvelope.mem_fiber
