import Mathlib

/-! Forcing a prescribed first offset while retaining one admissible prime progression. -/
namespace GapFirst

/-- Make N lower translates non-squarefree and keep the target translate
coprime to its progression modulus. -/
theorem protect_target (r M P N : ℕ) (hM : 0 < M) (hN : N ≤ P)
    (hcop : (2*r+P).Coprime (2*M)) :
    ∃ b D : ℕ, 0 < D ∧ (∃ u, b = r+M*u) ∧ M ∣ D ∧
      (2*b+P).Coprime (2*D) ∧
      ∀ v j : ℕ, j < N → ∃ d : ℕ, 1 < d ∧ d^2 ∣ 2*(b+D*v)+j := by
  induction N with
  | zero =>
    exact ⟨r,M,hM,⟨0,by simp⟩,dvd_rfl,hcop,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨b,D,hD,⟨u,hu⟩,⟨w,hw⟩,hc,hold⟩ := ih (by omega)
    let K := P.factorial
    let d := 2*D*K+1
    let z := (2*b+N)*K*(2*D*K+2)
    have hd : 1 < d := by
      have hk : 0 < K := Nat.factorial_pos _
      dsimp only [d]
      nlinarith
    have hkey : 2*(b+D*z)+N = (2*b+N)*d^2 := by dsimp [d,z]; ring
    have hbase : (2*(b+D*z)+P).Coprime (2*D) := by
      rw [show 2*(b+D*z)+P = (2*b+P)+(2*D)*z by ring, Nat.coprime_add_mul_left_left]
      exact hc
    have hKd : K.Coprime d := by
      unfold d
      rw [Nat.add_comm, Nat.coprime_add_mul_right_right]
      exact Nat.coprime_one_right _
    have hdiff : (P-N).Coprime d :=
      hKd.coprime_dvd_left (Nat.dvd_factorial (by omega) (by omega))
    have hnew : (2*(b+D*z)+P).Coprime d := by
      have heq : 2*(b+D*z)+P = (P-N) + d*((2*b+N)*d) := by
        calc
          _ = (P-N) + (2*(b+D*z)+N) := by omega
          _ = _ := by rw [hkey]; ring
      rw [heq, Nat.coprime_add_mul_left_left]; exact hdiff
    refine ⟨b+D*z, D*d^2, by positivity, ⟨u+w*z,by rw [hu,hw]; ring⟩,
      ⟨w*d^2,by rw [hw]; ring⟩, ?_, ?_⟩
    · simpa only [Nat.mul_assoc] using hbase.mul_right (hnew.pow_right 2)
    · intro v j hj
      by_cases hj' : j < N
      · rw [show b + D*z + D*d^2*v = b + D*(z+d^2*v) by ring]
        exact hold _ j hj'
      · have heq : j = N := by omega
        subst j
        refine ⟨d,hd,2*b+N+2*D*v,?_⟩
        calc
          _ = (2*(b+D*z)+N) + d^2*(2*D*v) := by ring
          _ = _ := by rw [hkey]; ring

/-- At a fixed prime offset P, find an actual prime endpoint with every
smaller offset blocked by a square divisor. -/
theorem prescribed_first (r M P L : ℕ) (hM : 0 < M)
    (hcop : (2*r+P).Coprime (2*M)) :
    ∃ n > L, n ≡ r [MOD M] ∧ (2*n+P).Prime ∧
      ∀ j < P, ¬ Squarefree (j*(2*n+j)) := by
  obtain ⟨b,D,hD,⟨u,hu⟩,⟨w,hw⟩,hc,avoid⟩ :=
    protect_target r M P P hM le_rfl hcop
  obtain ⟨q,hq,hprime,he⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (2*b+P+2*L) (q := 2*D) (by positivity) hc
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_exists_eq_add (show 2*b+P ≤ q by omega)).mp he.symm
  have hform : q = 2*(b+D*v)+P := by rw [hv]; ring
  refine ⟨b+D*v, by omega, ?_, hform ▸ hprime, ?_⟩
  · rw [hu,hw]
    change (r+M*u+M*w*v) % M = r % M
    simp [Nat.add_mod, Nat.mul_assoc]
  · intro j hj hs
    obtain ⟨d,hd,hdiv⟩ := avoid v j hj
    rw [pow_two] at hdiv
    have := Nat.isUnit_iff.mp (hs d (hdiv.trans (dvd_mul_left _ _)))
    omega

end GapFirst

#print axioms GapFirst.prescribed_first