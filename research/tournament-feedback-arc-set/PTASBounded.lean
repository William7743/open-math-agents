import PTASFinite
import PTASTable

namespace PTASBounded
open Computability Turing
open PTASHeader OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

/-- Fixing a size cap gives the exact machine, polynomial time bound and approximation
clauses of the official problem on all inputs below that cap, for every rational accuracy. -/
theorem bounded_main (N : ℕ) :
    ∃ (M : TM2ComputableAux Γ' Γ') (answer : Tolerance → Input → List ℕ),
      ∀ ε : Tolerance, ∃ bound : Polynomial ℕ,
        ∀ x : Input, x.1 ≤ N →
          let word := encodeInput ε x
          let result := (answer ε x).flatMap encodeNatural
          Nonempty (TM2OutputsInTime M.tm (word.map M.inputAlphabet.symm)
            (some (result.map M.outputAlphabet.symm)) (bound.eval word.length)) ∧
          (IsTournament x → ∃ ranking : Equiv.Perm (Fin x.1),
            answer ε x = List.ofFn (fun v => (ranking v).val) ∧
              ∀ σ : Equiv.Perm (Fin x.1), (cost x.2 ranking : ℚ) ≤ (1 + ε.val) * cost x.2 σ) := by
  obtain ⟨t, answer, ht⟩ := PTASFinite.exists_optimal_table N
  refine ⟨machine (PTASTable.stmt t), fun _ => answer, fun ε => ⟨Polynomial.X, ?_⟩⟩
  intro x hx
  obtain ⟨hit, π, hπ, hmin⟩ := ht x hx
  refine ⟨?_, fun _ => ⟨π, hπ, fun σ => ?_⟩⟩
  · simpa using eval_handler (PTASTable.stmt t) ε x _ (PTASTable.stepAux_eq_of_lookup none hit)
  · have h : (cost x.2 π : ℚ) ≤ cost x.2 σ := by exact_mod_cast hmin σ
    have hp := ε.property
    have hn : 0 ≤ (cost x.2 σ : ℚ) := by positivity
    nlinarith [mul_nonneg hp.le hn]

end PTASBounded
#print axioms PTASBounded.bounded_main
