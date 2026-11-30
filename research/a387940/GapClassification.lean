import Mathlib

namespace GapClassification

/-- A positive square gap has two factors greater than one exactly when the step
is greater than one. In that case, semiprimality forces both factors to be prime. -/
theorem squarefree_semiprime_gap_iff {n t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    Squarefree (t * (2 * n + t)) ∧ (t * (2 * n + t)).IsSemiprime ↔
      (t = 1 ∧ Squarefree (2 * n + 1) ∧ (2 * n + 1).IsSemiprime) ∨
      (t.Prime ∧ (2 * n + t).Prime) := by
  constructor
  · rintro ⟨hsf, hsp⟩
    by_cases ht₁ : t = 1
    · subst t
      exact Or.inl ⟨rfl, by simpa only [one_mul] using hsf,
        by simpa only [one_mul] using hsp⟩
    · right
      have hq : 0 < 2 * n + t := by omega
      have hq₁ : 2 * n + t ≠ 1 := by omega
      have hcount := hsp.2
      rw [ArithmeticFunction.cardFactors_mul (Nat.ne_of_gt ht) (Nat.ne_of_gt hq)]
        at hcount
      have htCount : ArithmeticFunction.cardFactors t ≠ 0 := by
        intro hc
        exact ht₁ (Nat.isAlmostPrime_zero_iff.mp ⟨Nat.ne_of_gt ht, hc⟩)
      have hqCount : ArithmeticFunction.cardFactors (2 * n + t) ≠ 0 := by
        intro hc
        exact hq₁ (Nat.isAlmostPrime_zero_iff.mp ⟨Nat.ne_of_gt hq, hc⟩)
      exact ⟨Nat.isAlmostPrime_one_iff.mp ⟨Nat.ne_of_gt ht, by omega⟩,
        Nat.isAlmostPrime_one_iff.mp ⟨Nat.ne_of_gt hq, by omega⟩⟩
  · rintro (⟨rfl, hsf, hsp⟩ | ⟨hp, hq⟩)
    · simpa only [one_mul] using And.intro hsf hsp
    · have hne : t ≠ 2 * n + t := by omega
      exact ⟨Nat.squarefree_mul_iff.mpr
        ⟨(Nat.coprime_primes hp hq).mpr hne,
          hp.prime.squarefree, hq.prime.squarefree⟩,
        hp.mul_isAlmostPrime_two hq⟩

/-- The gap in a square witness is positive and its factors are determined by the step. -/
theorem classify_square_witness {n m k : ℕ} (hn : 0 < n)
    (hsq : m ^ 2 = n ^ 2 + k) (hsf : Squarefree k) (hsp : k.IsSemiprime) :
    n < m ∧ k = (m - n) * (2 * n + (m - n)) ∧
      ((m - n = 1 ∧ Squarefree (2 * n + 1) ∧ (2 * n + 1).IsSemiprime) ∨
        ((m - n).Prime ∧ (2 * n + (m - n)).Prime)) := by
  have hk : 0 < k := Nat.pos_of_ne_zero hsp.1
  have hnm : n < m := lt_of_pow_lt_pow_left' 2 (by omega)
  have hm : n + (m - n) = m := Nat.add_sub_of_le hnm.le
  have hgap : k = (m - n) * (2 * n + (m - n)) := by
    have hexpand : (n + (m - n)) ^ 2 = n ^ 2 + (m - n) * (2 * n + (m - n)) := by
      ring
    rw [hm, hsq] at hexpand
    exact Nat.add_left_cancel hexpand
  refine ⟨hnm, hgap, (squarefree_semiprime_gap_iff hn (by omega)).mp ?_⟩
  rw [← hgap]
  exact ⟨hsf, hsp⟩

/-- The one-step witnesses have gap `2*n+1`. Every other witness has an odd
prime step of at least three, hence gap at least `6*n+9`. -/
theorem square_witness_gap_bounds {n m k : ℕ} (hn : 0 < n)
    (hsq : m ^ 2 = n ^ 2 + k) (hsf : Squarefree k) (hsp : k.IsSemiprime) :
    (m = n + 1 ∧ k = 2 * n + 1) ∨ (n + 3 ≤ m ∧ 6 * n + 9 ≤ k) := by
  obtain ⟨hnm, hgap, hclass⟩ := classify_square_witness hn hsq hsf hsp
  rcases hclass with ⟨ht, _, _⟩ | ⟨hp, hq⟩
  · left
    rw [ht, one_mul] at hgap
    exact ⟨by omega, hgap⟩
  · right
    have hge := hp.two_le
    have hne : m - n ≠ 2 := by
      intro ht
      rw [ht] at hq
      have hdvd : 2 ∣ 2 * n + 2 := ⟨n + 1, by omega⟩
      exact (show 2 * n + 2 ≠ 2 by omega) ((Nat.prime_dvd_prime_iff_eq
        Nat.prime_two hq).mp hdvd).symm
    have hstep : 3 ≤ m - n := by omega
    refine ⟨by omega, ?_⟩
    calc
      6 * n + 9 = 3 * (2 * n + 3) := by ring
      _ ≤ (m - n) * (2 * n + (m - n)) :=
        Nat.mul_le_mul hstep (by omega)
      _ = k := hgap.symm

/-- Existence of a squarefree semiprime square gap is equivalent to one of the
two step constructions. -/
theorem exists_square_witness_iff {n : ℕ} (hn : 0 < n) :
    (∃ k m : ℕ, Squarefree k ∧ k.IsSemiprime ∧ m ^ 2 = n ^ 2 + k) ↔
      (Squarefree (2 * n + 1) ∧ (2 * n + 1).IsSemiprime) ∨
      (∃ p : ℕ, p.Prime ∧ (2 * n + p).Prime) := by
  constructor
  · rintro ⟨k, m, hsf, hsp, hsq⟩
    rcases (classify_square_witness hn hsq hsf hsp).2.2 with
      ⟨_, h, h'⟩ | ⟨hp, hq⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨m - n, hp, hq⟩
  · rintro (⟨hsf, hsp⟩ | ⟨p, hp, hq⟩)
    · exact ⟨2 * n + 1, n + 1, hsf, hsp, by ring⟩
    · obtain ⟨hsf, hsp⟩ := (squarefree_semiprime_gap_iff hn hp.pos).mpr
        (Or.inr ⟨hp, hq⟩)
      exact ⟨p * (2 * n + p), n + p, hsf, hsp, by ring⟩

end GapClassification

#print axioms GapClassification.squarefree_semiprime_gap_iff
#print axioms GapClassification.classify_square_witness
#print axioms GapClassification.square_witness_gap_bounds
#print axioms GapClassification.exists_square_witness_iff
