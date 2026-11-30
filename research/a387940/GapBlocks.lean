import Mathlib

/-! Progressions of consecutive inputs resisting every bounded square-root offset. -/
namespace GapBlocks

/-- Any progression contains a subprogression on which each of the specified
consecutive translates has a nontrivial square divisor. -/
theorem square_divisor_progression (r M N : ℕ) (hM : 0 < M) :
    ∃ b D : ℕ, 0 < D ∧ (∃ u, b = r + M*u) ∧ M ∣ D ∧
      ∀ v j : ℕ, j < N → ∃ d : ℕ, 1 < d ∧ d^2 ∣ 2*(b+D*v)+j := by
  induction N with
  | zero =>
    exact ⟨r,M,hM,⟨0,by simp⟩,dvd_rfl,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨b,D,hD,⟨u,hu⟩,⟨w,hw⟩,hold⟩ := ih
    let d := 2*D+1
    let z := (2*b+N)*(2*D+2)
    refine ⟨b+D*z, D*d^2, by dsimp [d]; positivity,
      ⟨u+w*z, by rw [hu,hw]; ring⟩, ⟨w*d^2,by rw [hw]; ring⟩, ?_⟩
    intro v j hj
    by_cases hj' : j < N
    · rw [show b + D*z + D*d^2*v = b + D*(z + d^2*v) by ring]
      exact hold _ j hj'
    · have heq : j=N := by omega
      subst j
      refine ⟨d,by dsimp [d]; omega,2*b+N+2*D*v,?_⟩
      dsimp [d,z]; ring

/-- At each of L consecutive inputs of the subprogression, all first B
candidate squares have a difference divisible by a nontrivial square. -/
theorem bounded_offsets_fail (r M L B : ℕ) (hM : 0 < M) :
    ∃ b D : ℕ, 0 < D ∧ (∃ u, b = r+M*u) ∧ M ∣ D ∧
      ∀ v i t : ℕ, i < L → t ≤ B →
        ¬ Squarefree (t*(2*(b+D*v+i)+t)) := by
  obtain ⟨b,D,hD,hb,hm,hs⟩ := square_divisor_progression r M (2*L+B+1) hM
  refine ⟨b,D,hD,hb,hm,?_⟩
  intro v i t hi ht hsf
  obtain ⟨d,hd,hdiv⟩ := hs v (2*i+t) (by omega)
  have he : 2*(b+D*v)+(2*i+t) = 2*(b+D*v+i)+t := by ring
  rw [he,pow_two] at hdiv
  have hu := hsf d (hdiv.trans (dvd_mul_left _ _))
  have := Nat.isUnit_iff.mp hu
  omega
end GapBlocks

#print axioms GapBlocks.bounded_offsets_fail