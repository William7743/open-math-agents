import GapSpectrum
import GapBlocks

/-! Consequences for the least semiprime value and consecutive input intervals. -/
namespace GapConsequences
open GapSpectrum

/-- Known values of A387940 exceed every linear bound infinitely often in
each prescribed arithmetic progression. -/
theorem unbounded_ratio (r M C L : ℕ) (hM : 0 < M) :
    ∃ n > L, n ≡ r [MOD M] ∧ ∃ k : ℕ, C*n < k ∧
      IsLeast {a : ℕ | Squarefree a ∧ a.IsSemiprime ∧ IsSquare (n^2+a)} k := by
  obtain ⟨t,ht,_,often⟩ := unbounded_recurring_offsets r M C hM
  obtain ⟨n,hn,hr,hfirst⟩ := often (L+1)
  refine ⟨n,by omega,hr,value n t,?_,(first_iff_least n t (by omega)).mp hfirst⟩
  have htn := Nat.mul_lt_mul_of_pos_right ht (show 0 < n by omega)
  dsimp [value]
  nlinarith

/-- In every progression there are arbitrarily large soluble starts of blocks
on which no input admits a squarefree witness at offsets up to B. -/
theorem soluble_starts_of_hard_blocks (r M len B L : ℕ) (hM : 0 < M) :
    ∃ n > L, n ≡ r [MOD M] ∧
      (∃ k : ℕ, Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n^2+k)) ∧
      ∀ i < len, ∀ t ≤ B, ¬ Squarefree (value (n+i) t) := by
  obtain ⟨b,D,hD,⟨u,hu⟩,⟨w,hw⟩,blocked⟩ := GapBlocks.bounded_offsets_fail r M len B hM
  obtain ⟨p,hp,often⟩ := GapDensity.exists_prime_add_twice_in_class (M := D) (by omega) b
  obtain ⟨n,hn,hr,hq⟩ := often (b+L+1)
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_exists_eq_add (show b ≤ n by omega)).mp hr.symm
  have hgood := (GapClassification.squarefree_semiprime_gap_iff (by omega : 0 < n) hp.pos).mpr
    (Or.inr ⟨hp,hq⟩)
  refine ⟨n,by omega,?_,⟨value n p,hgood.1,hgood.2,n+p,by dsimp [value]; ring⟩,?_⟩
  · rw [hv,hu,hw]
    change (r+M*u+M*w*v) % M = r % M
    simp [Nat.add_mod,Nat.mul_assoc]
  · intro i hi t ht
    simpa only [hv,value] using blocked v i t hi ht
/-- Every prime larger than two is the exact first offset at arbitrarily large inputs. -/
theorem every_odd_prime_is_first {p : ℕ} (hp : p.Prime) (hodd : 2 < p) (L : ℕ) :
    ∃ n > L, IsLeast {k : ℕ | Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n^2+k)}
      (p*(2*n+p)) := by
  have hc : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (fun h =>
    (not_le_of_gt hodd) (Nat.le_of_dvd (by decide) h))
  have often := (nonunit_recurs_iff 0 1 p (by decide) (by omega)).mpr
    ⟨hp,by simpa using hc⟩
  obtain ⟨n,hn,_,hf⟩ := often (L+1)
  exact ⟨n,by omega,(first_iff_least n p (by omega)).mp hf⟩
end GapConsequences

#print axioms GapConsequences.every_odd_prime_is_first
#print axioms GapConsequences.unbounded_ratio
#print axioms GapConsequences.soluble_starts_of_hard_blocks