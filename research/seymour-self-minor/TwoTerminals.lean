import Mathlib

/-!
# Two named terminals from the finite labelled graph minor theorem

The external mathematical input is Robertson and Seymour, Graph Minors XXIII,
Theorem 1.7. Orient each finite induced graph arbitrarily and give all edges
a common label. Forgetting orientations yields the four-colour consequence
used below. This file checks the terminal-label specialization, including
coincident terminals. The labelled graph minor theorem is an explicit premise.

The conclusion is copied from the H1 declaration in the upstream reduction at
https://github.com/lefttosolve2/open-math-agents/blob/d26e1e10837d04a2e09fe0b987526f2bd8cbb626/reductions/opg-seymours-self-minor-conjecture.R3.H2.R1.lean#L22-L32
-/

namespace SelfMinorTerminals

def FourColourPair : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (s : ℕ → Set V) (colour : ℕ → V → Bool × Bool),
    (∀ i, (s i).Finite) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      ∀ x ∈ s i, ∃ z ∈ M x, colour i x = colour j z

theorem two_terminals (labelled : FourColourPair) :
    ∀ (V : Type) (G : SimpleGraph V) (s : ℕ → Set V) (l r : ℕ → V),
    (∀ i, (s i).Finite ∧ l i ∈ s i ∧ r i ∈ s i) → StrictMono (fun i => (s i).ncard) →
    ∃ i j, i < j ∧ ∃ M : V → Set V,
      (∀ x ∈ s i, (G.induce (M x)).Connected ∧ M x ⊆ s j) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, x ≠ y → Disjoint (M x) (M y)) ∧
      (∀ x ∈ s i, ∀ y ∈ s i, G.Adj x y → ∃ z ∈ M x, ∃ w ∈ M y, G.Adj z w) ∧
      l j ∈ M (l i) ∧ r j ∈ M (r i) := by
  classical
  intro V G s l r hs _
  let colour (i : ℕ) (x : V) : Bool × Bool := (decide (x=l i),decide (x=r i))
  obtain ⟨i,j,hij,M,hc,hd,ha,hcol⟩ := labelled V G s colour (fun k => (hs k).1)
  obtain ⟨x,hx,hxcol⟩ := hcol (l i) (hs i).2.1
  obtain ⟨y,hy,hycol⟩ := hcol (r i) (hs i).2.2
  have hl : x=l j := by simpa [colour] using (congrArg Prod.fst hxcol).symm
  have hr : y=r j := by simpa [colour] using (congrArg Prod.snd hycol).symm
  exact ⟨i,j,hij,M,hc,hd,ha,hl ▸ hx,hr ▸ hy⟩

end SelfMinorTerminals
