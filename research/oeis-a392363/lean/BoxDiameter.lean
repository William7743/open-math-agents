import IamondBase

namespace OMA.S_oeis_a392363

private theorem adj_coordinate_bounds {u v : ℤ × ℤ} (h : G.Adj u v) :
    |u.1 - v.1| ≤ 1 ∧ |u.2 - v.2| ≤ 1 := by
  change u ≠ v ∧
    (((u.1 = v.1 ∧ v.2 = u.2 + 1) ∨
      (u.2 = v.2 ∧ Even (u.1 + u.2) ∧ v.1 = u.1 + 1)) ∨
     ((v.1 = u.1 ∧ u.2 = v.2 + 1) ∨
      (v.2 = u.2 ∧ Even (v.1 + v.2) ∧ u.1 = v.1 + 1))) at h
  rcases h.2 with (⟨h₁, h₂⟩ | ⟨h₂, _, h₁⟩) | (⟨h₁, h₂⟩ | ⟨h₂, _, h₁⟩)
  all_goals exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

private theorem walk_coordinate_bounds {α : Type*} {H : SimpleGraph α}
    {f : α → ℤ} (hf : ∀ {s t}, H.Adj s t → |f s - f t| ≤ 1)
    {u v : α} (p : H.Walk u v) : |f u - f v| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons s t w h p ih =>
    calc
      |f s - f w| = |(f s - f t) + (f t - f w)| := by
        rw [sub_add_sub_cancel]
      _ ≤ |f s - f t| + |f t - f w| := abs_add_le _ _
      _ ≤ (p.cons h).length := by
        have he := hf h
        simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
        omega

/-- Every pair of cells of a polyiamond differs by less than its cardinality
in each lattice coordinate. -/
theorem coordinate_diameter {P : Finset (ℤ × ℤ)} (hP : IsPoly P)
    {u v : ℤ × ℤ} (hu : u ∈ P) (hv : v ∈ P) :
    |u.1 - v.1| < (P.card : ℤ) ∧ |u.2 - v.2| < (P.card : ℤ) := by
  classical
  obtain ⟨p, hp, _⟩ := hP.exists_path_of_dist ⟨u, hu⟩ ⟨v, hv⟩
  have hlen : p.length < P.card := by
    simpa using hp.length_lt
  have hrow := walk_coordinate_bounds (f := fun x : ↥(P : Set (ℤ × ℤ)) => x.val.1)
    (fun h => (adj_coordinate_bounds h).1) p
  have hcol := walk_coordinate_bounds (f := fun x : ↥(P : Set (ℤ × ℤ)) => x.val.2)
    (fun h => (adj_coordinate_bounds h).2) p
  exact ⟨lt_of_le_of_lt hrow (by exact_mod_cast hlen),
    lt_of_le_of_lt hcol (by exact_mod_cast hlen)⟩

#print axioms coordinate_diameter

end OMA.S_oeis_a392363
