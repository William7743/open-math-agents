import PTASLocal

namespace PTASExample

open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

/-- On five vertices, orient every edge from the larger index to the smaller
except for the edge from 0 to 3. -/
def five (u v : Fin 5) : Bool :=
  if u = 0 ∧ v = 3 then true else if u = 3 ∧ v = 0 then false else decide (v < u)

theorem tournament : IsTournament ⟨5, five⟩ := by
  unfold IsTournament
  decide

private def initial : Equiv.Perm (Fin 5) where
  toFun := ![3,4,1,2,0]
  invFun := ![4,2,3,0,1]
  left_inv := by decide
  right_inv := by decide

private theorem degree_eq : PTASDegree.π_deg five = initial := by
  have hord : ∀ a b : Fin 5, a < b →
      PTASDegree.inDegree five (initial.symm a) < PTASDegree.inDegree five (initial.symm b) ∨
      PTASDegree.inDegree five (initial.symm a) = PTASDegree.inDegree five (initial.symm b) ∧
        initial.symm a < initial.symm b := by decide +kernel
  have h : StrictMono (fun a => PTASDegree.π_deg five (initial.symm a)) :=
    fun {a b} hab => (PTASDegree.π_deg_lt_iff five).2 (hord a b hab)
  apply Equiv.ext
  intro v
  simpa using congrFun h.eq_id (initial v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem local_cost : cost five (PTASLocal.optimize five).1 = 2 := by
  rw [PTASLocal.optimize, PTASLocal.tabulate_eq, degree_eq]
  decide +kernel

theorem reverse_cost : cost five Fin.revPerm = 1 := by decide +kernel

/-- At accuracy 1/2 the degree-initialized local optimizer violates the target
approximation inequality against the reverse ranking. -/
theorem local_gap :
    ¬ ((cost five (PTASLocal.optimize five).1 : ℚ) ≤
      (1 + (1 / 2 : ℚ)) * cost five Fin.revPerm) := by
  rw [local_cost, reverse_cost]
  norm_num

end PTASExample
#print axioms PTASExample.local_gap
