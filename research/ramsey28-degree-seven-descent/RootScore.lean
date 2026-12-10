import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Logic.Equiv.Option
import Mathlib.SetTheory.Cardinal.Finite

namespace RootScore

open SimpleGraph

/-- Counts vertices distinct from `x` with exactly one common neighbor with `x`. -/
noncomputable def score {V : Type*} (G : SimpleGraph V) (x : V) : ℕ :=
  Nat.card {y : V // y ≠ x ∧ Nat.card (G.commonNeighbors x y) = 1}

theorem commonNeighbors_card_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x y : V) :
    Nat.card (G.commonNeighbors x y) = Nat.card (H.commonNeighbors (e x) (e y)) := by
  apply Nat.card_congr
  exact e.toEquiv.subtypeEquiv (fun z => by
    change (z ∈ G.commonNeighbors x y) ↔ (e z ∈ H.commonNeighbors (e x) (e y))
    simp only [mem_commonNeighbors, Iso.map_adj_iff])

theorem score_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : V) : score G x = score H (e x) := by
  unfold score
  apply Nat.card_congr
  exact e.toEquiv.subtypeEquiv (fun y => by
    change (y ≠ x ∧ Nat.card (G.commonNeighbors x y) = 1) ↔
      (e y ≠ e x ∧ Nat.card (H.commonNeighbors (e x) (e y)) = 1)
    rw [commonNeighbors_card_iso e, e.injective.ne_iff])

theorem degree_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (x : V) [Fintype (G.neighborSet x)] [Fintype (H.neighborSet (e x))] :
    G.degree x = H.degree (e x) := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  apply Fintype.card_congr
  exact e.toEquiv.subtypeEquiv (fun y => (e.map_adj_iff (v := x) (w := y)).symm)

/-- Adds one new vertex adjacent to the vertices of `A`. -/
def augment {V : Type*} (K : SimpleGraph V) (A : Set V) : SimpleGraph (Option V) :=
  SimpleGraph.fromRel fun x y => match x, y with
    | none, none => False
    | none, some b => b ∈ A
    | some a, none => a ∈ A
    | some a, some b => K.Adj a b

/-- Deleting a vertex and adding it back via its neighborhood recovers the original graph. -/
def augmentInduceIso {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V) :
    augment (G.induce {w | w ≠ v}) {x | G.Adj v x.val} ≃g G where
  toEquiv := Equiv.optionSubtypeNe v
  map_rel_iff' := by
    intro x y
    cases x with
    | none =>
      cases y with
      | none => simp [augment]
      | some y =>
        change G.Adj v y.val ↔ (none ≠ some y ∧ (G.Adj v y.val ∨ G.Adj v y.val))
        simp
    | some x =>
      cases y with
      | none =>
        change G.Adj x.val v ↔ (some x ≠ none ∧ (G.Adj v x.val ∨ G.Adj v x.val))
        simpa using (G.symm.iff x.val v)
      | some y =>
        change G.Adj x.val y.val ↔
          (some x ≠ some y ∧ (G.Adj x.val y.val ∨ G.Adj y.val x.val))
        exact ⟨fun h => ⟨fun hxy => h.ne (congrArg Subtype.val (Option.some.inj hxy)),
          Or.inl h⟩, fun h => h.2.elim id (fun hyx => hyx.symm)⟩

end RootScore
