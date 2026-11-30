import Mathlib

namespace GapUnit

/-- A proper divisor of a semiprime is one or prime. -/
theorem isOneOrPrimeOfProperDvdSemiprime {g x : ℕ}
    (hdvd : g ∣ x) (hlt : g < x) (hsp : x.IsSemiprime) : g = 1 ∨ g.Prime := by
  obtain ⟨a, ha⟩ := hdvd
  have hga : g * a ≠ 0 := by simpa only [← ha] using hsp.1
  have hg : g ≠ 0 := fun he => hga (by simp [he])
  have ha₀ : a ≠ 0 := fun he => hga (by simp [he])
  have ha₁ : a ≠ 1 := by
    intro he
    simp [ha, he] at hlt
  have hcount := hsp.2
  rw [ha, ArithmeticFunction.cardFactors_mul hg ha₀] at hcount
  have hcounta : ArithmeticFunction.cardFactors a ≠ 0 := fun he =>
    ha₁ (Nat.isAlmostPrime_zero_iff.mp ⟨ha₀, he⟩)
  by_cases hcountg : ArithmeticFunction.cardFactors g = 0
  · exact Or.inl (Nat.isAlmostPrime_zero_iff.mp ⟨hg, hcountg⟩)
  · exact Or.inr (Nat.isAlmostPrime_one_iff.mp ⟨hg, by omega⟩)

private theorem liftPrimeProduct {r M L p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hqL : 2 * r + 1 + 2 * L < q)
    (hmod : p * q ≡ 2 * r + 1 [MOD 2 * M]) :
    ∃ n > L, n ≡ r [MOD M] ∧ Squarefree (2 * n + 1) ∧ (2 * n + 1).IsSemiprime := by
  have hle : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add (show 2 * r + 1 ≤ p * q by omega)).mp hmod.symm
  have heq : p * q = 2 * (r + M * t) + 1 := by rw [ht]; ring
  have hclass : r ≡ r + M * t [MOD M] :=
    (Nat.modEq_iff_exists_eq_add (Nat.le_add_right r (M * t))).mpr ⟨t, rfl⟩
  refine ⟨r + M * t, by omega, hclass.symm, ?_⟩
  rw [← heq]
  exact ⟨Nat.squarefree_mul_iff.mpr
      ⟨(Nat.coprime_primes hp hq).mpr hpq.ne, hp.prime.squarefree, hq.prime.squarefree⟩,
    hp.mul_isAlmostPrime_two hq⟩

/-- The unit offset yields arbitrarily large squarefree semiprime gaps in a residue class
exactly when the progression forces at most one prime factor. -/
theorem cofinal_squarefree_semiprime_iff (r M : ℕ) (hM : 0 < M) :
    (∀ L : ℕ, ∃ n > L, n ≡ r [MOD M] ∧ Squarefree (2 * n + 1) ∧ (2 * n + 1).IsSemiprime) ↔
      Nat.gcd (2 * r + 1) (2 * M) = 1 ∨ (Nat.gcd (2 * r + 1) (2 * M)).Prime := by
  let g := Nat.gcd (2 * r + 1) (2 * M)
  have hga : g ∣ 2 * r + 1 := Nat.gcd_dvd_left _ _
  have hgd : g ∣ 2 * M := Nat.gcd_dvd_right _ _
  constructor
  · intro h
    obtain ⟨n, hn, hclass, _, hsp⟩ := h g
    have hmod : 2 * n + 1 ≡ 2 * r + 1 [MOD g] := ((hclass.mul_left' 2).add_right 1).of_dvd hgd
    have hdvd : g ∣ 2 * n + 1 :=
      Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hga))
    exact isOneOrPrimeOfProperDvdSemiprime hdvd (by omega) hsp
  · rintro (hg | hg) L
    · have hmod₀ : 2 * M ≠ 0 := by omega
      obtain ⟨p, hp, _, hpmod⟩ := Nat.exists_prime_gt_modEq_one 1 hmod₀
      obtain ⟨q, hqL, hq, hqmod⟩ :=
        Nat.forall_exists_prime_gt_and_modEq (p + (2 * r + 1 + 2 * L)) hmod₀ hg
      apply liftPrimeProduct hp hq (by omega) (by omega)
      simpa only [one_mul] using hpmod.mul hqmod
    · obtain ⟨a, ha⟩ := hga
      obtain ⟨d, hd⟩ := hgd
      have hd₀ : d ≠ 0 := by
        intro he
        rw [he, mul_zero] at hd
        omega
      have hcop : a.Coprime d := by
        apply Nat.mul_left_cancel hg.pos
        calc
          g * a.gcd d = (g * a).gcd (g * d) := (Nat.gcd_mul_left _ _ _).symm
          _ = g * 1 := by rw [← ha, ← hd, mul_one]
      obtain ⟨q, hqL, hq, hqmod⟩ :=
        Nat.forall_exists_prime_gt_and_modEq (g + (2 * r + 1 + 2 * L)) hd₀ hcop
      apply liftPrimeProduct hg hq (by omega) (by omega)
      simpa only [← ha, ← hd] using hqmod.mul_left' g

end GapUnit

#print axioms GapUnit.cofinal_squarefree_semiprime_iff
