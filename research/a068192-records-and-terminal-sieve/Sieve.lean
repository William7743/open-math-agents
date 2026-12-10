import Mathlib

namespace H3Sieve

/-- Offsets whose interval entries have no prime divisor at most `W`. -/
def survivors (F W : ℕ) : Finset ℕ :=
  (Finset.Ico 2 W).filter fun d => Nat.Coprime (F - d) W.factorial

/-- Failure of the short interval to contain a prime is equivalent to an
injective assignment of prime factors above the sieve cutoff, each bounded by
the square root of its interval entry. -/
theorem no_prime_iff_certificate {F W : ℕ} (hW : 3 ≤ W) (hF : 2 * W ≤ F) :
    (¬ ∃ p : ℕ, p.Prime ∧ p < F - 1 ∧ F - p < W) ↔
      ∃ q : ℕ → ℕ, Set.InjOn q (↑(survivors F W) : Set ℕ) ∧
        ∀ d ∈ survivors F W, (q d).Prime ∧ W < q d ∧
          q d ^ 2 ≤ F - d ∧ q d ∣ F - d := by
  constructor
  · intro hno
    let q : ℕ → ℕ := fun d => (F - d).minFac
    have hfactors (d : ℕ) (hd : d ∈ survivors F W) :
        (q d).Prime ∧ W < q d ∧ q d ^ 2 ≤ F - d ∧ q d ∣ F - d := by
      obtain ⟨hdI, hdCop⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdLower, hdUpper⟩ := Finset.mem_Ico.mp hdI
      have hqPrime : (q d).Prime := Nat.minFac_prime (by omega)
      have hqDvd : q d ∣ F - d := Nat.minFac_dvd _
      have hqUpper : W < q d := by
        by_contra! hle
        have hCommon := Nat.dvd_gcd hqDvd (hqPrime.dvd_factorial.mpr hle)
        change (F - d).gcd W.factorial = 1 at hdCop
        rw [hdCop, Nat.dvd_one] at hCommon
        exact hqPrime.ne_one hCommon
      have hComposite : ¬ (F - d).Prime := by
        intro hp
        exact hno ⟨F - d, hp, by omega, by omega⟩
      exact ⟨hqPrime, hqUpper, Nat.minFac_sq_le_self (by omega) hComposite, hqDvd⟩
    refine ⟨q, ?_, hfactors⟩
    have ordered {d e : ℕ} (hd : d ∈ survivors F W) (he : e ∈ survivors F W)
        (hle : d ≤ e) (hq : q d = q e) : d = e := by
      have hdUpper := (Finset.mem_Ico.mp (Finset.mem_filter.mp hd).1).2
      have heUpper := (Finset.mem_Ico.mp (Finset.mem_filter.mp he).1).2
      obtain ⟨_, hqUpper, _, hdDvd⟩ := hfactors d hd
      have heDvd := (hfactors e he).2.2.2
      rw [← hq] at heDvd
      have hDiff := Nat.dvd_sub hdDvd heDvd
      have hSub : (F - d) - (F - e) = e - d := by omega
      rw [hSub] at hDiff
      by_contra hne
      have hSmall := Nat.le_of_dvd (by omega : 0 < e - d) hDiff
      omega
    intro d hd e he hq
    rcases le_total d e with hle | hle
    · exact ordered hd he hle hq
    · exact (ordered he hd hle hq.symm).symm
  · rintro ⟨q, _, hfactors⟩ ⟨p, hp, hpUpper, hpLower⟩
    let d := F - p
    have hEntry : F - d = p := by dsimp [d]; omega
    have hd : d ∈ survivors F W := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Ico.mpr ⟨?_, hpLower⟩, ?_⟩
      · dsimp [d]; omega
      rw [hEntry]
      exact hp.coprime_factorial_of_lt (by omega)
    obtain ⟨hqPrime, _, hqSq, hqDvd⟩ := hfactors d hd
    rw [hEntry] at hqDvd hqSq
    have hqEq := (Nat.prime_dvd_prime_iff_eq hqPrime hp).mp hqDvd
    rw [hqEq] at hqSq
    have hpTwo := hp.two_le
    nlinarith

#print axioms no_prime_iff_certificate

end H3Sieve
