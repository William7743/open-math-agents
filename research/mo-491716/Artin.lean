import OMAReductions.R_mo_491716_R1
import Mathlib

open Polynomial

namespace OMA.BellProjective

/-- The residue weights of the Frobenius conjugates distinguish multisets of
exactly `p` elements when the Artin–Schreier polynomial divides `X^u - 1`.

The construction and injectivity argument are adapted from @nixhound's
`signed_artin_cofactor_bound` in `reductions/mo-491716.R1.H1.R1.lean`. -/
theorem exists_artin_multiset_sum_injective {p u : ℕ} [Fact p.Prime]
    (hu : 0 < u) (dv : (X^p-X-1 : (ZMod p)[X]) ∣ X^u-1) :
    ∃ w : ZMod p → ZMod u, ∀ s t : Multiset (ZMod p),
      s.card = p → t.card = p → (s.map w).sum = (t.map w).sum → s = t := by
  classical
  let A := (X^p-X-1 : (ZMod p)[X])
  have irred : Irreducible A := artin_irreducible p
  let : Fact (Irreducible A) := ⟨irred⟩
  let E := AdjoinRoot A
  let : NeZero u := ⟨hu.ne'⟩
  let θ := AdjoinRoot.root A
  have atRoot : aeval θ A = 0 := by simp [θ, AdjoinRoot.aeval_eq]
  have frobenius : θ^p = θ + 1 := by
    change aeval θ (X^p-X-1 : (ZMod p)[X]) = 0 at atRoot
    simp only [map_sub, map_pow, aeval_X, map_one] at atRoot
    linear_combination atRoot
  have period : θ^u = 1 := by
    have ev := (irred.dvd_iff_aeval_eq_zero atRoot).mpr dv
    apply sub_eq_zero.mp
    simpa using ev
  let exponent (a : ZMod p) := p^(-a).val
  let weight (a : ZMod p) : ZMod u := exponent a
  let splitPoly (s : Multiset (ZMod p)) := (s.map fun a => X-C a).prod
  let : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  have term (a : ZMod p) : θ^(exponent a) = θ - algebraMap (ZMod p) E a := by
    have cast := congrArg (algebraMap (ZMod p) E) (ZMod.natCast_zmod_val (-a))
    rw [map_natCast, map_neg] at cast
    dsimp only [exponent]
    rw [frob_iter frobenius, cast, sub_eq_add_neg]
  have eval (s : Multiset (ZMod p)) : aeval θ (splitPoly s) = θ^(s.map exponent).sum := by
    induction s using Multiset.induction_on with
    | empty => simp [splitPoly]
    | cons a s ih =>
      simp only [splitPoly, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
      change aeval θ ((X-C a)*splitPoly s) = θ^(exponent a+(s.map exponent).sum)
      rw [map_mul, map_sub, aeval_X, aeval_C, ih, pow_add, term]
  have castSum (s : Multiset (ZMod p)) :
      (((s.map exponent).sum : ℕ) : ZMod u) = (s.map weight).sum := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [weight, ih]
  refine ⟨weight, ?_⟩
  intro s t hs ht eq
  rw [← castSum, ← castSum] at eq
  have powers := pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq) period
  have vanishes : aeval θ (splitPoly s - splitPoly t) = 0 := by
    rw [map_sub, eval, eval, powers, sub_self]
  have divides := (irred.dvd_iff_aeval_eq_zero atRoot).mp vanishes
  have monicDegree (m : Multiset (ZMod p)) (card : m.card = p) :
      IsMonicOfDegree (splitPoly m) p :=
    ⟨(natDegree_multiset_prod_X_sub_C_eq_card _).trans card, monic_multisetProd_X_sub_C _⟩
  have same : splitPoly s = splitPoly t := by
    by_contra different
    have upper := (monicDegree s hs).natDegree_sub_lt (Fact.out : p.Prime).ne_zero (monicDegree t ht)
    have lower := natDegree_le_of_dvd divides (sub_ne_zero.mpr different)
    rw [show A.natDegree = p from trinomial_degree (Fact.out : p.Prime).one_lt] at lower
    omega
  simpa only [splitPoly, roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots same

end OMA.BellProjective
