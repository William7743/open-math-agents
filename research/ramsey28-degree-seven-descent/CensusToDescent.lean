import OMAReductions.R_RamseyNumbers_ramsey_number_three_nine_R1_H2_R1_H1_R1
import Coverage99

namespace RamseyCensus

open SimpleGraph OMA.R_RamseyNumbers_ramsey_number_three_nine_R1_H2_R1_H1_R1

/-- Exhaustiveness up to an isomorphism preserving the distinguished root. -/
def CensusCovers : Prop :=
  ∀ (J : SimpleGraph (Fin 28)) [DecidableRel J.Adj] (v : Fin 28),
    J.CliqueFree 3 → (J.induce {w | w ≠ v})ᶜ.CliqueFree 8 →
    (∀ x y, x ≠ y → ¬ J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) →
    (∀ w, J.degree w ≤ 7) → J.degree v = 7 → Coverage99.Covered J v

theorem descent_of_coverage (complete : CensusCovers) : H2 := by
  intro J inst v ht hi hc hd hv
  obtain ⟨_, w, hw, hs⟩ :=
    Coverage99.lower_score_of_covered J v (complete J v ht hi hc hd hv)
  rw [Catalogue99.score_eq_h1, Catalogue99.score_eq_h1] at hs
  exact ⟨w, hw, hs⟩

theorem ramsey_of_coverage (bounds : H1) (complete : CensusCovers) :
    RamseyNumbers.IsGraphRamsey 28 3 8 :=
  main bounds (descent_of_coverage complete)

#print axioms ramsey_of_coverage

end RamseyCensus

