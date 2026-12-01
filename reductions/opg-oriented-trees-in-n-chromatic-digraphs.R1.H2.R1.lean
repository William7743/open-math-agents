import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1
import Mathlib

/-!
# Critical hosts for Burr's conjecture

At threshold `n`, pass to a smallest induced subgraph still requiring at least
`n` colors. Deleting a vertex makes it colorable with `n - 1` colors, so each
vertex has at least `n - 1` neighbors. Keep one original arc on each adjacent
pair. An embedding in this oriented subgraph composes with the inclusion.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs

/-- A critical induced core and its minimum-degree certificate. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (n : ℕ), 2 ≤ n →
  (n : ℕ∞) ≤ G.chromaticNumber →
    ∃ S : Set V, (G.induce S).chromaticNumber = n ∧
      (∀ v : S, ((G.induce S).induce {x | x ≠ v}).Colorable (n-1)) ∧
      ∀ v : S, n-1 ≤ Nat.card ((G.induce S).neighborSet v)

/-- The embedding problem on oriented hosts with a critical underlying graph. -/
def H2 : Prop := ∀ (k : ℕ), 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
  let n := 2*k-2
  let G := SimpleGraph.fromRel D.Adj
  (∀ a b, D.Adj a b → ¬ D.Adj b a) →
  G.chromaticNumber = n →
  (∀ v, (G.induce {x | x ≠ v}).Colorable (n-1)) →
  (∀ v, n-1 ≤ Nat.card (G.neighborSet v)) →
  ∀ T : Digraph (Fin k), IsOrientedTree T →
    (¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val + 1) →
    ContainsSubdigraph D T

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1.H2 := by
  classical
  intro core embed k hk V _ D hχ T ht hpath
  let n := 2*k-2
  obtain ⟨S, hs, hd, hdeg⟩ := core V (SimpleGraph.fromRel D.Adj) n (by dsimp [n]; omega) hχ
  let idx := Fintype.equivFin V
  let E : Digraph S := ⟨fun a b => a ≠ b ∧ D.Adj a.val b.val ∧
    (¬ D.Adj b.val a.val ∨ idx a.val < idx b.val)⟩
  have asymm : ∀ a b, E.Adj a b → ¬ E.Adj b a := by
    intro a b hab hba
    obtain ⟨_, hab', h₁⟩ := hab
    obtain ⟨_, hba', h₂⟩ := hba
    exact (lt_asymm (h₁.resolve_left (not_not_intro hba')) (h₂.resolve_left (not_not_intro hab')))
  have underlying : SimpleGraph.fromRel E.Adj = (SimpleGraph.fromRel D.Adj).induce S := by
    ext a b
    change (a ≠ b ∧ (E.Adj a b ∨ E.Adj b a)) ↔
      a.val ≠ b.val ∧ (D.Adj a.val b.val ∨ D.Adj b.val a.val)
    constructor
    · rintro ⟨h, hab | hba⟩
      · exact ⟨fun eq => h (Subtype.ext eq), Or.inl hab.2.1⟩
      · exact ⟨fun eq => h (Subtype.ext eq), Or.inr hba.2.1⟩
    · rintro ⟨hne, h⟩
      have hne' : a ≠ b := fun eq => hne (congrArg Subtype.val eq)
      refine ⟨hne', ?_⟩
      by_cases hab : D.Adj a.val b.val
      · by_cases hba : D.Adj b.val a.val
        · rcases lt_or_gt_of_ne (fun he => hne (idx.injective he)) with hl | hl
          · exact Or.inl ⟨hne', hab, Or.inr hl⟩
          · exact Or.inr ⟨Ne.symm hne', hba, Or.inr hl⟩
        · exact Or.inl ⟨hne', hab, Or.inl hba⟩
      · exact Or.inr ⟨Ne.symm hne', h.resolve_left hab, Or.inl hab⟩
  obtain ⟨f, hf, hle⟩ := embed k hk S E asymm (underlying.symm ▸ hs)
    (underlying.symm ▸ hd) (underlying.symm ▸ hdeg) T ht hpath
  exact ⟨fun a => (f a).val, Subtype.val_injective.comp hf, fun a b h => (hle a b h).2.1⟩

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1