import IamondBase

namespace OMA.S_oeis_a392363

/-- Every cell can be moved to the origin by a symmetry of the adjacency graph. -/
theorem exists_iso_to_origin (z : ℤ × ℤ) : ∃ f : G ≃g G, f z = (0, 0) := by
  rcases z with ⟨a, b⟩
  by_cases h : Even (a + b)
  · let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
      { toFun := fun p => (p.1 - a, p.2 - b)
        invFun := fun p => (p.1 + a, p.2 + b)
        left_inv := by rintro ⟨x, y⟩; simp
        right_inv := by rintro ⟨x, y⟩; simp }
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, ?_⟩
    · rintro ⟨x, y⟩ ⟨u, v⟩
      change G.Adj (x - a, y - b) (u - a, v - b) ↔ G.Adj (x, y) (u, v)
      simp only [G, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, even_iff_two_dvd] at *
      omega
    · change (a - a, b - b) = (0, 0)
      simp
  · let e : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
      { toFun := fun p => (a - p.1, b - p.2)
        invFun := fun p => (a - p.1, b - p.2)
        left_inv := by rintro ⟨x, y⟩; simp
        right_inv := by rintro ⟨x, y⟩; simp }
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }, ?_⟩
    · rintro ⟨x, y⟩ ⟨u, v⟩
      change G.Adj (a - x, b - y) (a - u, b - v) ↔ G.Adj (x, y) (u, v)
      simp only [G, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, even_iff_two_dvd] at *
      omega
    · change (a - a, b - b) = (0, 0)
      simp

theorem isPoly_map_iff (f : G ≃g G) (S : Finset (ℤ × ℤ)) :
    IsPoly (S.map f.toEquiv.toEmbedding) ↔ IsPoly S := by
  have h : Set.BijOn f (↑S : Set (ℤ × ℤ)) (↑(S.map f.toEquiv.toEmbedding) : Set (ℤ × ℤ)) := by
    refine ⟨?_, f.toEquiv.injective.injOn, ?_⟩
    · intro x hx
      exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
    · intro y hy
      exact Finset.mem_map.mp hy
  exact (f.induce h).connected_iff.symm

#print axioms exists_iso_to_origin
#print axioms isPoly_map_iff

end OMA.S_oeis_a392363
