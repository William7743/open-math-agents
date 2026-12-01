import MRClique
import Mathlib.Combinatorics.SimpleGraph.Prod

/-! # The clique–bipartite box products satisfy the graph restrictions -/

namespace MRProductCore

open SimpleGraph

/-- The box product of an odd clique and a balanced complete bipartite graph. -/
abbrev graph (m s : ℕ) : SimpleGraph (Fin (2 * m + 1) × (Bool × Fin s)) :=
  (completeGraph (Fin (2 * m + 1))).boxProd (MRClique.bip s)

private theorem not_three_colorable {m s : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s) :
    ¬ (graph m s).Colorable 3 := by
  rintro ⟨c⟩
  let z : Bool × Fin s := (false, ⟨0, hs⟩)
  let lift (a : Fin 4) : Fin (2 * m + 1) := ⟨a.val, by have := a.isLt; omega⟩
  let f (a : Fin 4) : Fin 3 := c (lift a, z)
  have hinj : Function.Injective f := by
    intro a b h
    by_contra hab
    have hfin : lift a ≠ lift b := by
      intro he
      have hval := congrArg (Fin.val (n := 2 * m + 1)) he
      exact hab (Fin.ext hval)
    have he : (graph m s).Adj (lift a, z) (lift b, z) :=
      boxProd_adj.mpr (Or.inl ⟨hfin, rfl⟩)
    exact c.valid he h
  have hc := Fintype.card_le_of_injective f hinj
  simp at hc

private theorem not_top {m s : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s) :
    graph m s ≠ ⊤ := by
  let i : Fin (2 * m + 1) := ⟨0, by omega⟩
  let j : Fin (2 * m + 1) := ⟨1, by omega⟩
  let a : Bool × Fin s := (false, ⟨0, hs⟩)
  let b : Bool × Fin s := (true, ⟨0, hs⟩)
  have hij : i ≠ j := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    contradiction
  have hab : a ≠ b := by
    intro h
    have hside : false = true := congrArg Prod.fst h
    contradiction
  intro h
  have he : (graph m s).Adj (i, a) (j, b) := by
    rw [h]
    exact fun he => hij (congrArg Prod.fst he)
  rcases boxProd_adj.mp he with ⟨_, h⟩ | ⟨_, h⟩
  · exact hab h
  · exact hij h

private theorem no_split {m s : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s) :
    ¬ ∃ (hub : Fin (2 * m + 1) × (Bool × Fin s))
      (part : Fin (2 * m + 1) × (Bool × Fin s) → Bool),
      (∀ ⦃v w⦄, (graph m s).Adj v w → v ≠ hub → w ≠ hub → part v = part w) ∧
      (∃ v, v ≠ hub ∧ part v = false) ∧ (∃ v, v ≠ hub ∧ part v = true) := by
  classical
  rintro ⟨hub, part, same, ⟨v, hv, hfalse⟩, ⟨w, hw, htrue⟩⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin (2 * m + 1), i ≠ hub.1 := by
    let i₀ : Fin (2 * m + 1) := ⟨0, by omega⟩
    let i₁ : Fin (2 * m + 1) := ⟨1, by omega⟩
    by_cases h : i₀ = hub.1
    · refine ⟨i₁, fun he => ?_⟩
      have hval : (1 : ℕ) = 0 := congrArg Fin.val (he.trans h.symm)
      contradiction
    · exact ⟨i₀, h⟩
  have off_hub (y : Bool × Fin s) : (i, y) ≠ hub :=
    fun h => hi (congrArg Prod.fst h)
  have across {a b : Bool × Fin s} (hab : a.1 ≠ b.1) : part (i, a) = part (i, b) :=
    same (boxProd_adj.mpr (Or.inr ⟨MRClique.bip_adj.mpr hab, rfl⟩)) (off_hub a) (off_hub b)
  let z : Fin s := ⟨0, hs⟩
  have fiber_const (a : Bool × Fin s) : part (i, a) = part (i, (false, z)) := by
    rcases a with ⟨side, j⟩
    cases side
    · exact (across (a := (false, j)) (b := (true, z)) (by change false ≠ true; decide)).trans
        (across (a := (true, z)) (b := (false, z)) (by change true ≠ false; decide))
    · exact across (a := (true, j)) (b := (false, z)) (by change true ≠ false; decide)
  have part_const (x : Fin (2 * m + 1) × (Bool × Fin s)) (hx : x ≠ hub) :
      part x = part (i, (false, z)) := by
    rcases x with ⟨j, a⟩
    by_cases h : j = i
    · subst j
      exact fiber_const a
    · have he : (graph m s).Adj (j, a) (i, a) := boxProd_adj.mpr (Or.inl ⟨h, rfl⟩)
      exact (same he hx (off_hub a)).trans (fiber_const a)
  have h := (part_const v hv).trans (part_const w hw).symm
  rw [hfalse, htrue] at h
  contradiction

/-- The product is non-3-colorable, noncomplete, and has no one-vertex split. -/
theorem qualifies {m s : ℕ} (hm : 2 ≤ m) (hs : 1 ≤ s) :
    (¬ (graph m s).Colorable 3) ∧ graph m s ≠ ⊤ ∧
      (¬ ∃ (hub : Fin (2 * m + 1) × (Bool × Fin s))
        (part : Fin (2 * m + 1) × (Bool × Fin s) → Bool),
        (∀ ⦃v w⦄, (graph m s).Adj v w → v ≠ hub → w ≠ hub → part v = part w) ∧
        (∃ v, v ≠ hub ∧ part v = false) ∧ (∃ v, v ≠ hub ∧ part v = true)) :=
  ⟨not_three_colorable hm hs, not_top hm hs, no_split hm hs⟩

end MRProductCore

#print axioms MRProductCore.qualifies
