import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.TotalColouring

namespace MRLocal

variable {V : Type*}

/-- Combine vertex colours and symmetric edge colours into a total colouring. -/
theorem build (G : SimpleGraph V) {q : ℕ} (v : V → Fin q) (e : V → V → Fin q)
    (hs : ∀ x y, G.Adj x y → e x y = e y x)
    (hv : ∀ x y, G.Adj x y → v x ≠ v y)
    (he : ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → e x y ≠ e x z)
    (hi : ∀ x y, G.Adj x y → v x ≠ e x y) :
    G.TotalColorable q := by
  classical
  have existsRep (edge : Sym2 V) : ∃ p : V × V, s(p.1, p.2) = edge :=
    edge.inductionOn fun x y => ⟨(x, y), rfl⟩
  let rep (edge : G.edgeSet) := (existsRep edge.val).choose
  let colour (edge : G.edgeSet) := e (rep edge).1 (rep edge).2
  have colour_mk {x y} (h : G.Adj x y) :
      colour ⟨s(x, y), G.mem_edgeSet.mpr h⟩ = e x y := by
    let edge : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr h⟩
    have hrep : s((rep edge).1, (rep edge).2) = s(x, y) :=
      (existsRep edge.val).choose_spec
    change e (rep edge).1 (rep edge).2 = e x y
    rcases Sym2.eq_iff.mp hrep with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂]
      exact (hs x y h).symm
  refine ⟨Sum.elim v colour, hv, ?_, ?_⟩
  · intro edge edge' hne ⟨x, hx, hx'⟩
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp hx'
    have hxy : G.Adj x y := G.mem_edgeSet.mp (hy ▸ edge.property)
    have hxz : G.Adj x z := G.mem_edgeSet.mp (hz ▸ edge'.property)
    have heq : edge = ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ := Subtype.ext hy
    have heq' : edge' = ⟨s(x, z), G.mem_edgeSet.mpr hxz⟩ := Subtype.ext hz
    have hyz : y ≠ z := by
      intro h
      apply hne
      apply Subtype.ext
      exact hy.trans (h ▸ hz.symm)
    change colour edge ≠ colour edge'
    rw [heq, heq', colour_mk hxy, colour_mk hxz]
    exact he x y z hxy hxz hyz
  · intro x edge hx
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
    have hxy : G.Adj x y := G.mem_edgeSet.mp (hy ▸ edge.property)
    have heq : edge = ⟨s(x, y), G.mem_edgeSet.mpr hxy⟩ := Subtype.ext hy
    change v x ≠ colour edge
    rw [heq, colour_mk hxy]
    exact hi x y hxy

/-- Recover vertex colours and symmetric edge colours from a total colouring. -/
theorem decode (G : SimpleGraph V) {q : ℕ} [NeZero q] (hg : G.TotalColorable q) :
    ∃ (v : V → Fin q) (e : V → V → Fin q),
      (∀ x y, G.Adj x y → e x y = e y x) ∧
      (∀ x y, G.Adj x y → v x ≠ v y) ∧
      (∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → e x y ≠ e x z) ∧
      (∀ x y, G.Adj x y → v x ≠ e x y) := by
  classical
  obtain ⟨c, hv, he, hi⟩ := hg
  let e (x y : V) := if h : G.Adj x y then c (Sum.inr ⟨s(x, y), G.mem_edgeSet.mpr h⟩)
    else (0 : Fin q)
  have e_adj {x y} (h : G.Adj x y) :
      e x y = c (Sum.inr ⟨s(x, y), G.mem_edgeSet.mpr h⟩) := dif_pos h
  refine ⟨fun x => c (Sum.inl x), e, ?_, hv, ?_, ?_⟩
  · intro x y h
    rw [e_adj h, e_adj h.symm]
    exact congrArg (c ∘ Sum.inr) (Subtype.ext Sym2.eq_swap)
  · intro x y z hxy hxz hyz
    rw [e_adj hxy, e_adj hxz]
    refine he _ _ ?_ ⟨x, Sym2.mem_iff.mpr (Or.inl rfl), Sym2.mem_iff.mpr (Or.inl rfl)⟩
    intro h
    have hsym : s(x, y) = s(x, z) := congrArg Subtype.val h
    rcases Sym2.eq_iff.mp hsym with ⟨_, hy⟩ | ⟨hx, hy⟩
    · exact hyz hy
    · exact hyz (hy.trans hx)
  · intro x y hxy
    rw [e_adj hxy]
    exact hi _ _ (Sym2.mem_iff.mpr (Or.inl rfl))

end MRLocal

#print axioms MRLocal.build
#print axioms MRLocal.decode
