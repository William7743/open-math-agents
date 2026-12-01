import PTASLocal
import OMAReductions.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1

namespace PTASIntegration
open Computability Turing OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments
open OMA.R_opg_ptas_for_feedback_arc_set_in_tournaments_R1

/-- The uniform implementation and running-time bound still required by H1. -/
def RunsLocal (M : TM2ComputableAux Γ' Γ') (P : Polynomial ℕ) : Prop :=
  ∀ (ε : Tolerance) (x : Input),
    let w := encodeInput ε x
    let r := (PTASLocal.locRank x).flatMap encodeNatural
    Nonempty (TM2OutputsInTime M.tm (w.map M.inputAlphabet.symm)
      (some (r.map M.outputAlphabet.symm)) (P.eval w.length))

theorem h1_of_runs {M : TM2ComputableAux Γ' Γ'} {P : Polynomial ℕ} (h : RunsLocal M P) :
    H1 := by
  exact ⟨M, PTASLocal.locRank, P, fun ε x => ⟨h ε x, fun _ => PTASLocal.rank_spec x⟩⟩

end PTASIntegration
#print axioms PTASIntegration.h1_of_runs
