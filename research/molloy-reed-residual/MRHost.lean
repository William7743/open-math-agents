import FormalConjectures.Wikipedia.TotalColoringConjecture
import Mathlib

/-! # A graph containing the input and a connected pair of paths -/

namespace MRHost

open SimpleGraph

variable {n : ℕ}

def isolated (G : SimpleGraph (Fin n)) (i : Fin n) : Prop :=
  ∀ j, ¬ G.Adj i j

def link (G : SimpleGraph (Fin n)) (i : Fin n) (a b : Fin 5) : Prop :=
  (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b) ∨
  (a = 0 ∧ (b = 1 ∨ (b = 2 ∧ isolated G i))) ∨
  (b = 0 ∧ (a = 1 ∨ (a = 2 ∧ isolated G i)))

def consecutive (i j : Fin n) : Prop := i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The original graph sits in layer zero. Each column contains a backup clique,
and consecutive columns are linked along layers three and four. -/
def graph (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n × Fin 5) where
  Adj x y :=
    (x.2 = 0 ∧ y.2 = 0 ∧ G.Adj x.1 y.1) ∨
    (x.1 = y.1 ∧ link G x.1 x.2 y.2) ∨
    (x.2 = y.2 ∧ (x.2 = 3 ∨ x.2 = 4) ∧ consecutive x.1 y.1)
  symm := by
    constructor
    rintro x y (⟨hx, hy, h⟩ | ⟨hc, h⟩ | ⟨hc, ht, h⟩)
    · exact Or.inl ⟨hy, hx, h.symm⟩
    · right; left; refine ⟨hc.symm, ?_⟩
      rw [← hc]
      rcases h with ⟨ha, hb, hab⟩ | h | h
      · exact Or.inl ⟨hb, ha, hab.symm⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨hc.symm, hc ▸ ht, h.elim Or.inr Or.inl⟩)
  loopless := by
    constructor
    rintro x (⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩)
    · exact G.loopless.irrefl _ h
    · rcases h with ⟨_, _, h⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact h rfl
      all_goals rw [ha] at hb; rcases hb with h | ⟨h, _⟩ <;> contradiction
    · rcases h with h | h <;> omega

theorem adj_iff {G : SimpleGraph (Fin n)} {x y : Fin n × Fin 5} :
    (graph G).Adj x y ↔
      (x.2 = 0 ∧ y.2 = 0 ∧ G.Adj x.1 y.1) ∨
      (x.1 = y.1 ∧ link G x.1 x.2 y.2) ∨
      (x.2 = y.2 ∧ (x.2 = 3 ∨ x.2 = 4) ∧ consecutive x.1 y.1) := Iff.rfl

instance (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : DecidableRel (graph G).Adj :=
  fun x y => by change Decidable (_ ∨ _ ∨ _); unfold link isolated consecutive; infer_instance

def embed (G : SimpleGraph (Fin n)) : G ↪g graph G where
  toFun x := (x, 0)
  inj' _ _ h := congrArg Prod.fst h
  map_rel_iff' := by
    intro a b
    change (graph G).Adj (a,0) (b,0) ↔ G.Adj a b
    simp [adj_iff, link]

theorem not_top (G : SimpleGraph (Fin n)) (i : Fin n) : graph G ≠ ⊤ := by
  intro h
  have he : (graph G).Adj (i,0) (i,3) := by rw [h]; exact fun he => (by decide : (0 : Fin 5) ≠ 3) (congrArg Prod.snd he)
  simp [adj_iff, link] at he

theorem not_three_colorable (G : SimpleGraph (Fin n)) (i : Fin n) :
    ¬ (graph G).Colorable 3 := by
  rintro ⟨c⟩
  let f (a : Fin 4) := c (i,a.succ)
  have hi : Function.Injective f := by
    intro a b h
    by_contra! hab
    have he : (graph G).Adj (i,a.succ) (i,b.succ) := by
      apply adj_iff.mpr
      exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _,
        fun h => hab (Fin.succ_injective _ h)⟩⟩)
    exact c.valid he h
  have hc := Fintype.card_le_of_injective f hi
  simp at hc

end MRHost
