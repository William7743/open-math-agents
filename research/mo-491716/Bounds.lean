import Artin
import Count

open Finset Polynomial OMA.S_mo_491716 RepeatedDenominatorPacking

namespace OMA.BellProjective

theorem repeated_pole_bound {p u : ℕ} [Fact p.Prime] (hu : 0 < u)
    (dv : (X^p-X-1 : (ZMod p)[X]) ∣ X^u-1) {j : ℕ} (hj : j ≤ p) :
    (∑ s : Fin (j+1), p.choose s.val *
      ((p-s.val).multichoose (p-j) * s.val.multichoose (j-s.val))) ≤ u := by
  haveI : NeZero u := ⟨hu.ne'⟩
  obtain ⟨w,uniq⟩ := exists_artin_multiset_sum_injective hu dv
  have hinj : Function.Injective (fun s : Sym (ZMod p) p => weightSum w s) := by
    intro s t eq
    exact Sym.ext (uniq s t s.property t.property eq)
  have hc := (sum_multichoose_le_pairCount (α:=ZMod p) p j).trans (pairCount_le_card w hj hinj)
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using hc

private theorem bound17 {u : ℕ} (hu : 0 < u) (dv : (X^17-X-1 : (ZMod 17)[X]) ∣ X^u-1) :
    99983076956 ≤ u := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h := repeated_pole_bound (p:=17) (u:=u) (j:=8) hu dv (by decide)
  have count : (∑ s : Fin (8+1), (17:ℕ).choose s.val *
      ((17-s.val).multichoose (17-8) * s.val.multichoose (8-s.val))) = 99983076956 := by
    simp only [Nat.multichoose_eq, Nat.choose_eq_descFactorial_div_factorial,
      Fin.sum_univ_succ, Fin.sum_univ_zero] <;> decide
  rwa [count] at h

/-- The largest prime factor's cofactor is already excluded by packing. -/
theorem large_factor_by_count :
    ¬ (X^17-X-1 : (ZMod 17)[X]) ∣ X^19152352117-1 :=
  fun dv => (by decide : ¬ 99983076956 ≤ 19152352117) (bound17 (by decide) dv)

end OMA.BellProjective

#print axioms OMA.BellProjective.repeated_pole_bound
#print axioms OMA.BellProjective.large_factor_by_count
