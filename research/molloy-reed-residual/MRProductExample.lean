import MRClique
import MRProduct
import Mathlib.Data.Fintype.Option

namespace MRProductExample

open SimpleGraph

/-- A vertex and all its incident edges require distinct colors in a total coloring. -/
theorem degree_add_one_le_totalChromaticNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    G.degree x + 1 ≤ G.totalChromaticNumber := by
  have hmin : G.TotalColorable G.totalChromaticNumber :=
    Nat.sInf_mem (s := {n | G.TotalColorable n}) ⟨_, G.totalColorable_card_add_card⟩
  obtain ⟨c, _, hedge, hinc⟩ := hmin
  let edge (y : G.neighborSet x) : G.edgeSet := ⟨s(x, y.val), G.mem_edgeSet.mpr y.property⟩
  have edge_mem (y : G.neighborSet x) : x ∈ (edge y : Sym2 V) :=
    Sym2.mem_iff.mpr (Or.inl rfl)
  have edge_injective : Function.Injective edge := by
    intro y z h
    apply Subtype.ext
    have hpair : s(x, y.val) = s(x, z.val) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hpair with ⟨_, hy⟩ | ⟨hx, hy⟩
    · exact hy
    · exact hy.trans hx
  let color : Option (G.neighborSet x) → Fin G.totalChromaticNumber
    | none => c (Sum.inl x)
    | some y => c (Sum.inr (edge y))
  have color_injective : Function.Injective color := by
    intro y z h
    cases y with
    | none =>
      cases z with
      | none => rfl
      | some z => exact (hinc x (edge z) (edge_mem z) h).elim
    | some y =>
      cases z with
      | none => exact (hinc x (edge y) (edge_mem y) h.symm).elim
      | some z =>
        by_contra hne
        exact hedge (edge y) (edge z) (fun heq => hne (congrArg some (edge_injective heq)))
          ⟨x, edge_mem y, edge_mem z⟩ h
  simpa only [Fintype.card_option, card_neighborSet_eq_degree, Fintype.card_fin] using
    Fintype.card_le_of_injective color color_injective

/-- The box product of an odd clique and a balanced complete bipartite graph has a total
coloring meeting the maximum-degree lower bound. -/
theorem odd_clique_box_bip_totalChromaticNumber (m s : ℕ) (hm : 1 ≤ m) (hs : 1 ≤ s) :
    ((completeGraph (Fin (2 * m + 1))).boxProd (MRClique.bip s)).totalChromaticNumber =
      2 * m + 1 + s := by
  classical
  let q := 2 * m + 1
  let G := completeGraph (Fin q)
  let H := MRClique.bip s
  have hq : 2 ≤ q := by dsimp [q]; omega
  let : NeZero q := ⟨by omega⟩
  let : NeZero s := ⟨by omega⟩
  let a := MRClique.bip_vertex s q hq
  have hu : (G.boxProd H).TotalColorable (q + s) :=
    MRProduct.totalColorable G H (MRClique.odd_total m) a (fun _ _ h => a.valid h)
      MRClique.bip_edge (fun x y _ => MRClique.bip_edge_symm x y)
      (fun _ _ _ hxy hxz hyz h => hyz (MRClique.bip_edge_inj hxy hxz h))
  change (G.boxProd H).totalChromaticNumber = q + s
  apply le_antisymm (Nat.sInf_le (s := {n | (G.boxProd H).TotalColorable n}) hu)
  let x : Fin q × (Bool × Fin s) := (⟨0, by omega⟩, false, ⟨0, by omega⟩)
  have hl := degree_add_one_le_totalChromaticNumber (G.boxProd H) x
  rw [degree_boxProd] at hl
  change q + s ≤ (G.boxProd H).totalChromaticNumber
  simp [G, H] at hl ⊢
  omega

end MRProductExample
