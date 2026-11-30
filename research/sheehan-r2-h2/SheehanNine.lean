import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Fintype.Powerset

/-! A nine-vertex certificate for the residual-factor domination obstruction. -/

namespace SheehanNine

open SimpleGraph

abbrev V := Fin 9

/-- The successor on the green cycles `(0,2,6,8,3,5)` and `(1,4,7)`. -/
def greenNext (u : V) : V := ([2, 4, 6, 5, 7, 0, 8, 1, 3] : List V).get u

private def graphOfSucc (next : V → V) (noFixed : ∀ u, next u ≠ u) : SimpleGraph V where
  Adj u v := next u = v ∨ next v = u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => h.elim (noFixed u) (noFixed u)⟩

/-- The red Hamiltonian cycle uses the natural cyclic numbering. -/
def red : SimpleGraph V := graphOfSucc (· + 1) (by decide)

/-- The green two-factor. -/
def green : SimpleGraph V := graphOfSucc greenNext (by decide)

/-- The union of the red and green edges. -/
def graph : SimpleGraph V := red ⊔ green

instance : DecidableRel red.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

instance : DecidableRel green.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem red_adj (u v : V) : red.Adj u v ↔ u + 1 = v ∨ v + 1 = u := Iff.rfl

theorem green_adj (u v : V) : green.Adj u v ↔ greenNext u = v ∨ greenNext v = u := Iff.rfl

theorem disjoint_colors : ∀ u v, red.Adj u v → ¬ green.Adj u v := by decide

theorem red_degree : ∀ u, red.degree u = 2 := by decide

theorem green_degree : ∀ u, green.degree u = 2 := by decide

theorem graph_degree : ∀ u, graph.degree u = 4 := by decide

/-- The three vertices of the green triangle. -/
def triangle : Finset V := {1, 4, 7}

private theorem green_preserves_triangle :
    ∀ u v, green.Adj u v → (u ∈ triangle ↔ v ∈ triangle) := by decide

private theorem green_short_walk_certificate : ∀ u v : V,
    (u ∈ triangle ↔ v ∈ triangle) →
    u = v ∨ green.Adj u v ∨ (∃ w, green.Adj u w ∧ green.Adj w v) ∨
      (∃ w x, green.Adj u w ∧ green.Adj w x ∧ green.Adj x v) := by decide

theorem green_reachable_iff (u v : V) :
    green.Reachable u v ↔ (u ∈ triangle ↔ v ∈ triangle) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => rfl
    | cons h _ ih => exact (green_preserves_triangle _ _ h).trans ih
  · intro h
    rcases green_short_walk_certificate u v h with rfl | huv | ⟨w, huw, hwv⟩ | ⟨w, x, huw, hwx, hxv⟩
    · exact .rfl
    · exact ⟨.cons huv .nil⟩
    · exact ⟨.cons huw (.cons hwv .nil)⟩
    · exact ⟨.cons huw (.cons hwx (.cons hxv .nil))⟩

theorem green_not_connected : ¬ green.Connected := by
  intro hc
  have h := (green_reachable_iff 0 1).mp (hc 0 1)
  exact (by decide : ¬ ((0 : V) ∈ triangle ↔ (1 : V) ∈ triangle)) h

theorem green_no_shift : ∀ u v : V, green.Adj u v → ¬ green.Adj (u + 1) (v + 1) :=
  by decide

/-- Each crossing edge occurs once, with its first endpoint on the given side. -/
def cutSize (S : Finset V) : ℕ :=
  ((S ×ˢ (Finset.univ \ S)).filter fun p => graph.Adj p.1 p.2).card

theorem nontrivial_cut_size : ∀ S : Finset V,
    2 ≤ S.card → S.card ≤ 7 → 4 < cutSize S := by
  decide +kernel

/-- Independence is measured only in the red cycle. -/
def RedIndependent (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ red.Adj u v

/-- Each vertex is in `S` or has a green neighbor in `S`. -/
def GreenDominating (S : Finset V) : Prop :=
  ∀ u : V, u ∈ S ∨ ∃ v ∈ S, green.Adj u v

private instance (S : Finset V) : Decidable (RedIndependent S) := by
  unfold RedIndependent
  infer_instance

private instance (S : Finset V) : Decidable (GreenDominating S) := by
  unfold GreenDominating
  infer_instance

theorem no_independent_dominator : ∀ S : Finset V, RedIndependent S → ¬ GreenDominating S := by
  decide +kernel

/-- The given red Hamiltonian cycle viewed as a walk in the union. -/
def redWalk : graph.Walk 0 0 :=
  .cons (v := 1) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (by decide) .nil

/-- The spanning cycle `0,1,2,3,4,7,8,6,5,0` in the union. -/
def alternateWalk : graph.Walk 0 0 :=
  .cons (v := 1) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (by decide) .nil

theorem redWalk_hamiltonian : redWalk.IsCycle ∧ ∀ u : V, u ∈ redWalk.support := by
  constructor
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    decide
  · decide

theorem alternateWalk_hamiltonian :
    alternateWalk.IsCycle ∧ ∀ u : V, u ∈ alternateWalk.support := by
  constructor
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    decide
  · decide

theorem redWalk_edges (u v : V) : s(u, v) ∈ redWalk.edges ↔ red.Adj u v := by
  exact (by decide : ∀ u v : V, s(u, v) ∈ redWalk.edges ↔ red.Adj u v) u v

theorem alternateWalk_new_edges : alternateWalk.edges.toFinset ≠ redWalk.edges.toFinset := by
  decide

end SheehanNine

#print axioms SheehanNine.disjoint_colors
#print axioms SheehanNine.red_degree
#print axioms SheehanNine.green_degree
#print axioms SheehanNine.graph_degree
#print axioms SheehanNine.green_reachable_iff
#print axioms SheehanNine.green_not_connected
#print axioms SheehanNine.green_no_shift
#print axioms SheehanNine.nontrivial_cut_size
#print axioms SheehanNine.no_independent_dominator
#print axioms SheehanNine.redWalk_hamiltonian
#print axioms SheehanNine.redWalk_edges
#print axioms SheehanNine.alternateWalk_hamiltonian
#print axioms SheehanNine.alternateWalk_new_edges
