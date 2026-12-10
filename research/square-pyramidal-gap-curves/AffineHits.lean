import AffineRigid
import FourTerms

/-!
# Finitely many matches for affine square pyramidal formulas

The difference after clearing the denominator is a nonzero polynomial of degree at most
three. Its integer roots give all matches for a target with nonzero slope.
-/

namespace PyramidalAffine

open OMA.S_oeis_a000330 Polynomial

local notation "P" => generalizedPolygonalPyramidal 4

/-- A fixed triple of affine formulas for the indices matches a target of nonzero slope
at most three times. -/
theorem finite_hits {u v w a b c m h : ℤ} (hm : m ≠ 0) :
    ∃ S : Finset ℤ, S.card ≤ 3 ∧ ∀ t : ℤ, t ∈ S ↔
      P (u * t + a) + P (v * t + b) + P (w * t + c) = m * t + h := by
  let A (s r : ℤ) : Polynomial ℤ := C s * X + C r
  let F (p : Polynomial ℤ) := p * (p + 1) * (2 * p + 1)
  let q := F (A u a) + F (A v b) + F (A w c) - 6 * A m h
  have hdeg : q.natDegree ≤ 3 := by
    dsimp [q, F, A]
    compute_degree!
  have heval (t : ℤ) : q.eval t =
      6 * (P (u * t + a) + P (v * t + b) + P (w * t + c) - (m * t + h)) := by
    simp only [q, F, A, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_ofNat]
    linear_combination -PyramidFour.six_mul (u * t + a) - PyramidFour.six_mul (v * t + b) -
      PyramidFour.six_mul (w * t + c)
  have hq : q ≠ 0 := by
    intro hz
    apply hm
    apply affine_rigid (u := u) (v := v) (w := w) (a := a) (b := b) (c := c) (h := h)
    intro t
    have he := heval t
    rw [hz, eval_zero] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by decide))
  refine ⟨q.roots.toFinset, (Multiset.toFinset_card_le _).trans ((card_roots' q).trans hdeg), ?_⟩
  intro t
  rw [Multiset.mem_toFinset, mem_roots hq]
  change q.eval t = 0 ↔ _
  simp [heval, sub_eq_zero]

/-- A finite family of triples of affine index formulas can match a target of nonzero slope
only on a finite set of integer parameters. -/
theorem finite_hits_family {ι : Type*} [Finite ι] (u v w a b c : ι → ℤ) {m h : ℤ}
    (hm : m ≠ 0) :
    {t : ℤ | ∃ i, P (u i * t + a i) + P (v i * t + b i) + P (w i * t + c i) =
      m * t + h}.Finite := by
  let hits (i : ι) : Set ℤ := {t | P (u i * t + a i) + P (v i * t + b i) +
    P (w i * t + c i) = m * t + h}
  have hfinite (i : ι) : (hits i).Finite := by
    obtain ⟨S, _, hS⟩ := finite_hits (u := u i) (v := v i) (w := w i)
      (a := a i) (b := b i) (c := c i) (h := h) hm
    exact S.finite_toSet.subset fun t ht => (hS t).mpr ht
  convert Set.finite_iUnion hfinite using 1
  ext t
  simp [hits]

end PyramidalAffine

#print axioms PyramidalAffine.finite_hits
#print axioms PyramidalAffine.finite_hits_family
