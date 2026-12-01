import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import MRLocal

open SimpleGraph

namespace MRClique

/-- The complete graph on `2 * m + 1` vertices admits a total coloring with
`2 * m + 1` colors. The color of an edge is the sum of its endpoints, and
vertex colors are the corresponding diagonal sums. -/
theorem odd_total (m : ℕ) :
    (completeGraph (Fin (2 * m + 1))).TotalColorable (2 * m + 1) := by
  let n := 2 * m + 1
  let : NeZero n := ⟨by dsimp [n]; omega⟩
  let p := (ZMod.finEquiv n).toEquiv
  have hn : Odd n := ⟨m, rfl⟩
  change (completeGraph (Fin n)).TotalColorable n
  refine MRLocal.build (completeGraph (Fin n)) (fun x => p.symm (p x + p x))
    (fun x y => p.symm (p x + p y)) ?_ ?_ ?_ ?_
  · intros
    rw [add_comm]
  · intro x y hxy h
    have hd := p.symm.injective h
    apply hxy
    apply p.injective
    apply sub_eq_zero.mp
    apply (ZMod.add_self_eq_zero_iff_eq_zero hn).mp
    calc
      (p x - p y) + (p x - p y) = (p x + p x) - (p y + p y) := by abel
      _ = 0 := by rw [hd, sub_self]
  · intro x y z _ _ hyz h
    exact hyz (p.injective (add_left_cancel (p.symm.injective h)))
  · intro x y hxy h
    exact hxy (p.injective (add_left_cancel (p.symm.injective h)))

/-- The complete bipartite graph with two classes of size `s`. -/
def bip (s : ℕ) : SimpleGraph (Bool × Fin s) :=
  (completeGraph Bool).comap Prod.fst

@[simp] theorem bip_adj {s : ℕ} {a b : Bool × Fin s} :
    (bip s).Adj a b ↔ a.1 ≠ b.1 := Iff.rfl

instance (s : ℕ) : DecidableRel (bip s).Adj :=
  fun a b => inferInstanceAs (Decidable (a.1 ≠ b.1))

private theorem sameOtherSide {a b c : Bool} (hb : a ≠ b) (hc : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

@[simp] theorem bip_degree (s : ℕ) (a : Bool × Fin s) : (bip s).degree a = s := by
  let e : (bip s).neighborSet a ≃ Fin s :=
    { toFun := fun x => x.val.2
      invFun := fun i => ⟨(!a.1, i), by
        change a.1 ≠ !a.1
        cases a.1 <;> decide⟩
      left_inv := fun x => Subtype.ext (Prod.ext
        (sameOtherSide (by cases a.1 <;> decide : a.1 ≠ !a.1) x.property) rfl)
      right_inv := fun _ => rfl }
  simpa only [← card_neighborSet_eq_degree, Fintype.card_fin] using Fintype.card_congr e

/-- The two classes give a proper vertex coloring in any palette of size at least two. -/
def bip_vertex (s q : ℕ) (hq : 2 ≤ q) : (bip s).Coloring (Fin q) :=
  Coloring.mk (fun a => if a.1 then ⟨1, by omega⟩ else ⟨0, by omega⟩) (by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    change a ≠ b at h
    intro heq
    have hv := congrArg Fin.val heq
    cases a <;> cases b <;> simp_all)

/-- The two within-class coordinates determine the edge color by addition modulo `s`. -/
def bip_edge {s : ℕ} [NeZero s] (a b : Bool × Fin s) : Fin s :=
  let p := (ZMod.finEquiv s).toEquiv
  p.symm (p a.2 + p b.2)

theorem bip_edge_symm {s : ℕ} [NeZero s] (a b : Bool × Fin s) :
    bip_edge a b = bip_edge b a := by
  simp only [bip_edge, add_comm]

theorem bip_edge_inj {s : ℕ} [NeZero s] {a b c : Bool × Fin s}
    (hb : (bip s).Adj a b) (hc : (bip s).Adj a c) (h : bip_edge a b = bip_edge a c) :
    b = c := by
  let p := (ZMod.finEquiv s).toEquiv
  change p.symm (p a.2 + p b.2) = p.symm (p a.2 + p c.2) at h
  exact Prod.ext (sameOtherSide hb hc) (p.injective (add_left_cancel (p.symm.injective h)))

end MRClique

#print axioms MRClique.odd_total
#print axioms MRClique.bip_degree
#print axioms MRClique.bip_vertex
#print axioms MRClique.bip_edge_symm
#print axioms MRClique.bip_edge_inj
