import Mathlib

/-! A fixed prime shift for arbitrarily large points of a residue class. -/

namespace GapDensity

/-- The two even-separated linear forms admit a common reduced residue class. -/
theorem exists_coprime_shift (r d : ℕ) (hd : d ≠ 0) :
    ∃ a : ℕ, a.Coprime d ∧ (a + 2 * r).Coprime d := by
  let residue (q : ℕ) : ℕ := if q ∣ 2 * r + 1 then 2 else 1
  have hpair : Set.Pairwise (↑d.primeFactors : Set ℕ) (fun q q' => q.Coprime q') := by
    intro q hq q' hq' hne
    have hqPrime := (Nat.mem_primeFactors.mp hq).1
    have hq'Prime := (Nat.mem_primeFactors.mp hq').1
    exact hqPrime.coprime_iff_not_dvd.mpr fun h =>
      ((Nat.dvd_prime hq'Prime).mp h).elim hqPrime.ne_one hne
  obtain ⟨a, ha⟩ := Nat.chineseRemainderOfFinset residue id d.primeFactors
    (fun q hq => (Nat.mem_primeFactors.mp hq).1.ne_zero) hpair
  have hlocal (q : ℕ) (hq : q.Prime) :
      (¬q ∣ residue q) ∧ (¬q ∣ residue q + 2 * r) := by
    by_cases h : q ∣ 2 * r + 1
    · rw [show residue q = 2 by simp [residue, h]]
      constructor
      · intro htwo
        rcases (Nat.dvd_prime Nat.prime_two).mp htwo with hOne | rfl
        · exact hq.ne_one hOne
        · omega
      · intro hsum
        have hdifference := Nat.dvd_sub hsum h
        have hone : q ∣ 1 := by
          convert hdifference using 1
          omega
        exact hq.ne_one (Nat.dvd_one.mp hone)
    · rw [show residue q = 1 by simp [residue, h]]
      exact ⟨fun hOne => hq.ne_one (Nat.dvd_one.mp hOne), by simpa [Nat.add_comm] using h⟩
  refine ⟨a, ?_, ?_⟩
  · by_contra h
    obtain ⟨q, hq, hqa, hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have heq := ha q ((Nat.mem_primeFactors_of_ne_zero hd).mpr ⟨hq, hqd⟩)
    exact (hlocal q hq).1 ((heq.dvd_iff (dvd_refl q)).mp hqa)
  · by_contra h
    obtain ⟨q, hq, hqa, hqd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have heq := ha q ((Nat.mem_primeFactors_of_ne_zero hd).mpr ⟨hq, hqd⟩)
    exact (hlocal q hq).2 (((heq.add_right (2 * r)).dvd_iff (dvd_refl q)).mp hqa)

/-- Each residue class modulo a positive modulus contains arbitrarily large `n`
for which `2 * n + p` is prime for a single fixed prime `p`. -/
theorem exists_prime_add_twice_in_class {M : ℕ} (hM : M ≠ 0) (r : ℕ) :
    ∃ p : ℕ, p.Prime ∧ ∀ L : ℕ, ∃ n > L, n ≡ r [MOD M] ∧ (2 * n + p).Prime := by
  have hD : 2 * M ≠ 0 := mul_ne_zero (by decide) hM
  obtain ⟨a, ha, har⟩ := exists_coprime_shift r (2 * M) hD
  obtain ⟨p, -, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq 2 hD ha
  have hpr : (p + 2 * r).Coprime (2 * M) := by
    rw [Nat.coprime_iff_gcd_eq_one, (hpa.add_right (2 * r)).gcd_eq]
    exact har
  refine ⟨p, hp, fun L => ?_⟩
  obtain ⟨Q, hQL, hQ, hQr⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (p + 2 * r + 2 * L) hD hpr
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add (show p + 2 * r ≤ Q by omega)).mp hQr.symm
  have hQn : Q = 2 * (r + M * t) + p := by
    rw [ht, Nat.mul_add, ← Nat.mul_assoc]
    omega
  refine ⟨r + M * t, by omega, ?_, hQn ▸ hQ⟩
  rw [Nat.mul_comm M t, Nat.add_mul_modulus_modEq_iff]

end GapDensity

#print axioms GapDensity.exists_prime_add_twice_in_class
