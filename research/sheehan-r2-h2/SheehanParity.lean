import FormalConjectures.Wikipedia.LovaszPlummerConjecture

/-! Parity of the number of off-rim edges in a closed walk. -/

namespace SheehanParity
open SimpleGraph

/-- Along any walk, the parity of the number of color changes is determined by
the endpoint colors. Here the count is expressed using the complementary edges. -/
private theorem walk_count {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (χ : V → Bool) (R : Finset (Sym2 V))
    (colors : ∀ {x y}, G.Adj x y → (s(x,y) ∈ R ↔ χ x ≠ χ y))
    {x y : V} (p : G.Walk x y) :
    p.length % 2 = ((p.edges.filter (fun f => decide (f ∉ R))).length +
      (if χ x = χ y then 0 else 1)) % 2 := by
  induction p with
  | nil => simp
  | @cons u v w huv q ih =>
    simp only [Walk.length_cons, Walk.edges_cons, List.filter_cons]
    by_cases ht : s(u,v) ∈ R
    · have hc := (colors huv).mp ht
      simp only [ht, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      cases hu : χ u <;> cases hv : χ v <;> cases hw : χ w <;>
        simp_all <;> omega
    · have hc : χ u = χ v := by
        by_contra h
        exact ht ((colors huv).mpr h)
      simp only [ht, not_false_eq_true, decide_true, if_true, List.length_cons, hc]
      omega

/-- If the edges of the reference rim are precisely those crossing a two-color
cut, each even-length closed walk in the full graph uses an even number of
off-rim edges, counted with multiplicity. -/
theorem even_chords_of_alternating_cut {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v w : V} (c : G.Walk v v) (χ : V → Bool)
    (colors : ∀ {x y}, G.Adj x y → (s(x,y) ∈ c.edges ↔ χ x ≠ χ y))
    (d : G.Walk w w) (hlen : Even d.length) :
    Even (d.edges.filter (fun f => decide (f ∉ c.edges))).length := by
  have h := walk_count χ c.edges.toFinset (by intro x y h; simpa only [List.mem_toFinset] using colors h) d
  rw [Nat.even_iff]
  simpa using h.symm.trans (by exact Nat.even_iff.mp hlen)
end SheehanParity

#print axioms SheehanParity.even_chords_of_alternating_cut