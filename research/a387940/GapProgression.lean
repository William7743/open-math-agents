import Mathlib

namespace GapProgression

/-- For any prime cutoff and any size bound, some even number above the bound
is divisible by all primes up to the cutoff. Its successor has a square factor,
and adding a prime beyond the cutoff gives a prime. -/
theorem exists_large_prime_offset (B L : ℕ) :
    ∃ n > L, (∀ r : ℕ, r.Prime → r ≤ B → r ∣ 2 * n) ∧
      ¬ Squarefree (2 * n + 1) ∧ ∃ p > B, p.Prime ∧ (2 * n + p).Prime := by
  let M := 2 * (B + 1).factorial
  have hM : M ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (Nat.factorial_pos _))
  obtain ⟨p, hp, hpB, hpM⟩ := Nat.exists_prime_gt_modEq_one B hM
  let a := p * p + p - 1
  have haSucc : a + 1 = p * p + p := by
    dsimp [a]
    have := hp.pos
    omega
  have haM : a ≡ 1 [MOD M] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [haSucc]
    exact (hpM.mul hpM).add hpM
  have hcopM : a.Coprime M :=
    Nat.coprime_of_mul_modEq_one 1 (by simpa using haM)
  have hcopP : a.Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro ha
    have hSucc : p ∣ a + 1 := ⟨p + 1, by rw [haSucc, Nat.mul_add, Nat.mul_one]⟩
    have hone : p ∣ 1 := by
      apply Nat.modEq_zero_iff_dvd.mp
      exact (Nat.modEq_zero_iff_dvd.mpr ha).add_left_cancel
        (by simpa using Nat.modEq_zero_iff_dvd.mpr hSucc)
    exact hp.ne_one (Nat.dvd_one.mp hone)
  have hmod_ne : M * (p * p) ≠ 0 := mul_ne_zero hM (mul_ne_zero hp.ne_zero hp.ne_zero)
  obtain ⟨q, hqL, hq, hqa⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2 * L + p) hmod_ne
      (hcopM.mul_right (hcopP.mul_right hcopP))
  have hqp : q ≡ p [MOD M] :=
    (hqa.of_mul_right (p * p)).trans (haM.trans hpM.symm)
  have hdM : M ∣ q - p := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply (Nat.ModEq.refl p).add_right_cancel
    rwa [Nat.sub_add_cancel (by omega : p ≤ q), zero_add]
  have hd2 : 2 ∣ q - p := (dvd_mul_right 2 ((B + 1).factorial)).trans hdM
  let n := (q - p) / 2
  have hn : 2 * n + p = q := by
    dsimp [n]
    rw [Nat.mul_div_cancel' hd2, Nat.sub_add_cancel (by omega : p ≤ q)]
  have hnM : M ∣ 2 * n := by
    rwa [show 2 * n = q - p by omega]
  have hnP : p * p ∣ 2 * n + 1 := by
    have hqSucc : q + 1 ≡ p * p + p [MOD p * p] := by
      rw [← haSucc]
      exact (hqa.of_mul_left M).add_right 1
    have hzero : p * p ≡ 0 [MOD p * p] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    apply Nat.modEq_zero_iff_dvd.mp
    apply (Nat.ModEq.refl p).add_right_cancel
    rw [show (2 * n + 1) + p = q + 1 by omega, zero_add]
    simpa using hqSucc.trans (hzero.add_right p)
  refine ⟨n, by omega, ?_, ?_, p, hpB, hp, ?_⟩
  · intro r hr hrB
    exact (Nat.dvd_factorial hr.pos (by omega : r ≤ B + 1)).trans
      ((dvd_mul_left ((B + 1).factorial) 2).trans hnM)
  · exact fun hs => Nat.squarefree_iff_prime_squarefree.mp hs p hp hnP
  · rwa [hn]

end GapProgression

#print axioms GapProgression.exists_large_prime_offset
