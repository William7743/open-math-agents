import OMAStatements.S_opg_ptas_for_feedback_arc_set_in_tournaments
import PTASDegree
import PTASMoves
import PTASDescent

namespace PTASLocal
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

/-- Store both rank directions in vectors before starting the next pass. -/
def tabulate {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) where
  toFun := (Vector.ofFn π).get
  invFun := (Vector.ofFn π.symm).get
  left_inv x := by simp
  right_inv x := by simp

@[simp] theorem tabulate_eq {n : ℕ} (π : Equiv.Perm (Fin n)) : tabulate π = π := by
  ext x
  simp [tabulate]

def neighbors {n : ℕ} (π : Equiv.Perm (Fin n)) : List (Equiv.Perm (Fin n)) :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun t => tabulate (PTAS.move π u t)

theorem length_neighbors {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (neighbors π).length = n*n := by simp [neighbors, List.length_flatMap]

theorem mem_neighbors {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    σ ∈ neighbors π ↔ ∃ u, ∀ a b, a ≠ u → b ≠ u → (π a < π b ↔ σ a < σ b) := by
  simp only [neighbors, List.mem_flatMap, List.mem_map, tabulate_eq]
  simp [PTAS.exists_move_iff]

def optimize {n : ℕ} (adj : Fin n → Fin n → Bool) :=
  PTASDescent.run (cost adj) neighbors (n*n) (tabulate (PTASDegree.π_deg adj))

theorem cost_le {n : ℕ} (adj : Fin n → Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    cost adj π ≤ n*n := by
  simpa [cost] using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n × Fin n)))
    (fun e => adj e.1 e.2 = true ∧ π e.2 < π e.1))

theorem budget {n : ℕ} (adj : Fin n → Fin n → Bool) :
    cost adj (optimize adj).1 + (optimize adj).2 ≤ cost adj (PTASDegree.π_deg adj) := by
  simpa [optimize] using PTASDescent.run_cost_add_steps_le (cost adj) neighbors (n*n)
    (tabulate (PTASDegree.π_deg adj))

def locRank (x : Input) : List ℕ := List.ofFn fun v => ((optimize x.2).1 v).val

/-- The exact ranking conditions of the proposed H1 preprocessor. -/
theorem rank_spec (x : Input) :
    ∃ πloc πdeg : Equiv.Perm (Fin x.1),
      locRank x = List.ofFn (fun v => (πloc v).val) ∧ cost x.2 πloc ≤ cost x.2 πdeg ∧
      (∀ u v, πdeg u < πdeg v →
        (Finset.univ.filter (fun a => x.2 a u = true)).card ≤
        (Finset.univ.filter (fun a => x.2 a v = true)).card) ∧
      ∀ u (σ : Equiv.Perm (Fin x.1)),
        (∀ a b, a ≠ u → b ≠ u → (σ a < σ b ↔ πloc a < πloc b)) →
        cost x.2 πloc ≤ cost x.2 σ := by
  refine ⟨(optimize x.2).1, PTASDegree.π_deg x.2, rfl, ?_,
    fun _ _ h => PTASDegree.inDegree_le_of_rank_lt x.2 h, ?_⟩
  · have h := budget x.2
    omega
  · intro u σ h
    apply PTASDescent.run_local_min (cost x.2) neighbors (x.1*x.1)
      (tabulate (PTASDegree.π_deg x.2)) (cost_le _ _) σ
    exact (mem_neighbors _ _).2 ⟨u, fun a b ha hb => (h a b ha hb).symm⟩

end PTASLocal
#print axioms PTASLocal.rank_spec
#print axioms PTASLocal.budget
