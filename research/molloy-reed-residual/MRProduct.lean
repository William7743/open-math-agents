import MRLocal
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Combinatorics.SimpleGraph.Prod

namespace MRProduct

variable {V W : Type*}

/-- A total coloring of the first factor extends to the box product by shifting the
colors in each layer and using a disjoint set of colors for edges of the second factor. -/
theorem totalColorable (G : SimpleGraph V) (H : SimpleGraph W) {q s : ℕ} [NeZero q]
    (hg : G.TotalColorable q) (a : W → Fin q)
    (ha : ∀ x y, H.Adj x y → a x ≠ a y)
    (b : W → W → Fin s) (hs : ∀ x y, H.Adj x y → b x y = b y x)
    (he : ∀ x y z, H.Adj x y → H.Adj x z → y ≠ z → b x y ≠ b x z) :
    (G.boxProd H).TotalColorable (q + s) := by
  classical
  obtain ⟨v, e, hsymm, hvertex, hedge, hinc⟩ := MRLocal.decode G hg
  let low := Fin.castAdd s (n := q)
  let high := Fin.natAdd q (m := s)
  have low_injective : Function.Injective low := Fin.castAdd_injective q s
  have high_injective : Function.Injective high := by
    intro c d h
    apply Fin.ext
    have hval := congrArg Fin.val h
    change q + c.val = q + d.val at hval
    exact Nat.add_left_cancel hval
  have disjoint (c : Fin q) (d : Fin s) : low c ≠ high d := by
    intro h
    have hval := congrArg Fin.val h
    change c.val = q + d.val at hval
    have hlt := c.isLt
    omega
  let vertex (x : V × W) := low (a x.2 + v x.1)
  let edge (x y : V × W) :=
    if x.2 = y.2 then low (a x.2 + e x.1 y.1) else high (b x.2 y.2)
  have horizontal {x y : V × W} (h : x.2 = y.2) :
      edge x y = low (a x.2 + e x.1 y.1) := if_pos h
  have vertical {x y : V × W} (h : H.Adj x.2 y.2) :
      edge x y = high (b x.2 y.2) := if_neg h.ne
  refine MRLocal.build (G.boxProd H) vertex edge ?_ ?_ ?_ ?_
  · intro x y hxy
    rcases SimpleGraph.boxProd_adj.mp hxy with ⟨h, h₂⟩ | ⟨h, _⟩
    · rw [horizontal h₂, horizontal h₂.symm, hsymm _ _ h, h₂]
    · rw [vertical h, vertical h.symm, hs _ _ h]
  · intro x y hxy hcolor
    have hcolor' := low_injective hcolor
    change a x.2 + v x.1 = a y.2 + v y.1 at hcolor'
    rcases SimpleGraph.boxProd_adj.mp hxy with ⟨h, h₂⟩ | ⟨h, h₁⟩
    · rw [h₂] at hcolor'
      exact hvertex _ _ h (add_left_cancel hcolor')
    · rw [h₁] at hcolor'
      exact ha _ _ h (add_right_cancel hcolor')
  · intro x y z hxy hxz hyz
    rcases SimpleGraph.boxProd_adj.mp hxy with ⟨hxy, hy₂⟩ | ⟨hxy, hy₁⟩
    · rcases SimpleGraph.boxProd_adj.mp hxz with ⟨hxz, hz₂⟩ | ⟨hxz, _⟩
      · rw [horizontal hy₂, horizontal hz₂]
        intro hc
        apply hedge _ _ _ hxy hxz (fun h => hyz (Prod.ext h (hy₂.symm.trans hz₂)))
        exact add_left_cancel (low_injective hc)
      · rw [horizontal hy₂, vertical hxz]
        exact disjoint _ _
    · rcases SimpleGraph.boxProd_adj.mp hxz with ⟨hxz, hz₂⟩ | ⟨hxz, hz₁⟩
      · rw [vertical hxy, horizontal hz₂]
        exact Ne.symm (disjoint _ _)
      · rw [vertical hxy, vertical hxz]
        intro hc
        exact he _ _ _ hxy hxz (fun h => hyz (Prod.ext (hy₁.symm.trans hz₁) h))
          (high_injective hc)
  · intro x y hxy
    change low (a x.2 + v x.1) ≠ edge x y
    rcases SimpleGraph.boxProd_adj.mp hxy with ⟨h, h₂⟩ | ⟨h, _⟩
    · rw [horizontal h₂]
      intro hc
      exact hinc _ _ h (add_left_cancel (low_injective hc))
    · rw [vertical h]
      exact disjoint _ _

end MRProduct
