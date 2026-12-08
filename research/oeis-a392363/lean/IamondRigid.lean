import IamondMove
import IamondOrient

namespace OMA.S_oeis_a392363

private theorem adj_cases (p q : ℤ × ℤ) :
    G.Adj p q ↔ q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1) ∨
      q = (p.1 + (if (p.1 + p.2) % 2 = 0 then 1 else -1), p.2) := by
  rcases p with ⟨r, c⟩
  rcases q with ⟨s, t⟩
  simp only [G, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, even_iff_two_dvd]
  split <;> omega

private def route (p a b c q : ℤ × ℤ) : Prop :=
  a ≠ (0, 0) ∧ b ≠ (0, 0) ∧ c ≠ (0, 0) ∧
    G.Adj p a ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c q

private theorem route_map (f : G ≃g G) (h0 : f (0, 0) = (0, 0)) {p a b c q : ℤ × ℤ}
    (h : route p a b c q) : route (f p) (f a) (f b) (f c) (f q) := by
  rcases h with ⟨ha, hb, hc, hpa, hab, hbc, hcq⟩
  refine ⟨?_, ?_, ?_, f.map_adj_iff.mpr hpa, f.map_adj_iff.mpr hab,
    f.map_adj_iff.mpr hbc, f.map_adj_iff.mpr hcq⟩ <;>
    rw [← h0] <;> exact fun he => ‹_ ≠ _› (f.toEquiv.injective he)

/-- The six cells whose distance from the origin is two are fixed with its star. -/
theorem fixes_radius_two (f : G ≃g G) (h0 : f (0, 0) = (0, 0))
    (hstar : ∀ p, G.Adj (0, 0) p → f p = p)
    {p q : ℤ × ℤ} (hp : G.Adj (0, 0) p) (hq : G.Adj p q) : f q = q := by
  have e₁ : f (0, 1) = (0, 1) := hstar _ ((origin_neighbours _).mpr (Or.inl rfl))
  have e₂ : f (0, -1) = (0, -1) := hstar _ ((origin_neighbours _).mpr (Or.inr (Or.inl rfl)))
  have e₃ : f (1, 0) = (1, 0) := hstar _ ((origin_neighbours _).mpr (Or.inr (Or.inr rfl)))
  have h₁ : route (0, 1) (-1, 1) (-1, 0) (-1, -1) (0, -1) := by
    norm_num [route, adj_cases]
  have h₂ : route (0, 1) (0, 2) (1, 2) (1, 1) (1, 0) := by
    norm_num [route, adj_cases]
  have h₃ : route (0, -1) (0, -2) (1, -2) (1, -1) (1, 0) := by
    norm_num [route, adj_cases]
  have unique {p a b c q : ℤ × ℤ}
      (ends : (p, q) = ((0, 1), (0, -1)) ∨ (p, q) = ((0, 1), (1, 0)) ∨
        (p, q) = ((0, -1), (1, 0)))
      (h : route p a b c q) :
      (a, c) = if q = (0, -1) then ((-1, 1), (-1, -1))
        else if p = (0, 1) then ((0, 2), (1, 1)) else ((0, -2), (1, -1)) := by
    obtain ⟨ha, hb, hc, hpa, hab, hbc, hcq⟩ := h
    simp only [Prod.mk.injEq] at ends
    rcases ends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      have hcq' := (adj_cases _ _).mp hcq.symm <;>
      have hpa' := (adj_cases _ _).mp hpa <;>
      clear hcq hpa <;>
      rcases hpa' with rfl | rfl | rfl <;>
      rcases hcq' with rfl | rfl | rfl <;>
      norm_num at ha <;> norm_num at hc <;>
      have hab' := (adj_cases _ _).mp hab <;>
      rcases hab' with rfl | rfl | rfl <;>
      norm_num [adj_cases] at hbc <;> norm_num at hb <;> norm_num
  have u₁ := route_map f h0 h₁
  have u₂ := route_map f h0 h₂
  have u₃ := route_map f h0 h₃
  rw [e₁, e₂] at u₁
  rw [e₁, e₃] at u₂
  rw [e₂, e₃] at u₃
  have c₁ := unique (Or.inl rfl) u₁
  have c₂ := unique (Or.inr (Or.inl rfl)) u₂
  have c₃ := unique (Or.inr (Or.inr rfl)) u₃
  norm_num [Prod.mk.injEq] at c₁ c₂ c₃
  rcases (origin_neighbours _).mp hp with rfl | rfl | rfl <;>
    rcases (adj_cases _ _).mp hq with rfl | rfl | rfl <;>
    norm_num at * <;> tauto

/-- Conjugating by a lattice symmetry gives the same rigidity at any cell. -/
theorem fixes_radius_two_at (f : G ≃g G) {z p q : ℤ × ℤ}
    (hz : f z = z) (hstar : ∀ x, G.Adj z x → f x = x)
    (hp : G.Adj z p) (hq : G.Adj p q) : f q = q := by
  obtain ⟨g, hg⟩ := exists_iso_to_origin z
  let k := g.comp (f.comp g.symm)
  have k_apply (x : ℤ × ℤ) : k (g x) = g (f x) := by
    change g (f (g.symm (g x))) = g (f x)
    exact congrArg (fun y => g (f y)) (g.toEquiv.symm_apply_apply x)
  have k_at_origin : k (0, 0) = (0, 0) := by
    rw [← hg, k_apply, hz]
  have k_star (x : ℤ × ℤ) (hx : G.Adj (0, 0) x) : k x = x := by
    obtain ⟨y, rfl⟩ := g.toEquiv.surjective x
    rw [← hg] at hx
    change G.Adj (g z) (g y) at hx
    change k (g y) = g y
    rw [k_apply, hstar y (g.map_adj_iff.mp hx)]
  have hp' := g.map_adj_iff.mpr hp
  rw [hg] at hp'
  have h := fixes_radius_two k k_at_origin k_star hp' (g.map_adj_iff.mpr hq)
  rw [k_apply] at h
  exact g.toEquiv.injective h

/-- A fixed star determines the symmetry on the whole reachable component. -/
theorem fixes_of_reachable (f : G ≃g G) {z x : ℤ × ℤ}
    (hz : f z = z) (hstar : ∀ y, G.Adj z y → f y = y)
    (hr : G.Reachable z x) : f x = x := by
  obtain ⟨w⟩ := hr
  have propagate {u v : ℤ × ℤ} (w : G.Walk u v) :
      (f u = u ∧ ∀ y, G.Adj u y → f y = y) →
        (f v = v ∧ ∀ y, G.Adj v y → f y = y) := by
    induction w with
    | nil => exact id
    | cons h _ ih =>
      rintro ⟨hu, hu_star⟩
      exact ih ⟨hu_star _ h, fun _ hy => fixes_radius_two_at f hu hu_star h hy⟩
  exact (propagate w ⟨hz, hstar⟩).1

theorem fixes_of_isPoly (f : G ≃g G) {S : Finset (ℤ × ℤ)} (hS : IsPoly S)
    {z x : ℤ × ℤ} (hzS : z ∈ S) (hxS : x ∈ S)
    (hz : f z = z) (hstar : ∀ y, G.Adj z y → f y = y) : f x = x :=
  fixes_of_reachable f hz hstar <|
    (hS.preconnected ⟨z, hzS⟩ ⟨x, hxS⟩).map
      (SimpleGraph.Embedding.induce (S : Set (ℤ × ℤ))).toHom

theorem lattice_reachable_from_origin (p : ℤ × ℤ) : G.Reachable (0, 0) p := by
  have horizontal (r c : ℤ) : G.Reachable (r, c) (r, c + 1) :=
    ((adj_cases _ _).mpr (Or.inl rfl)).reachable
  have vertical (r c : ℤ) : G.Reachable (r, c) (r + 1, c) := by
    have evenStep (d : ℤ) (hd : (r + d) % 2 = 0) : G.Reachable (r, d) (r + 1, d) := by
      apply SimpleGraph.Adj.reachable
      apply (adj_cases _ _).mpr
      exact Or.inr (Or.inr (by simp [hd]))
    by_cases h : (r + c) % 2 = 0
    · exact evenStep c h
    · exact (horizontal r c).trans <|
        (evenStep (c + 1) (by omega)).trans (horizontal (r + 1) c).symm
  rcases p with ⟨r, c⟩
  have hRow : G.Reachable (0, 0) (r, 0) := by
    induction r using Int.induction_on with
    | zero => exact .rfl
    | succ i ih => exact ih.trans (vertical i 0)
    | pred i ih =>
      simpa using ih.trans (show G.Reachable (- (i : ℤ), 0) (-(i : ℤ) - 1, 0) by
        convert (vertical (-(i : ℤ) - 1) 0).symm using 2; omega)
  have hCol : G.Reachable (r, 0) (r, c) := by
    induction c using Int.induction_on with
    | zero => exact .rfl
    | succ i ih => exact ih.trans (horizontal r i)
    | pred i ih =>
      simpa using ih.trans (show G.Reachable (r, -(i : ℤ)) (r, -(i : ℤ) - 1) by
        convert (horizontal r (-(i : ℤ) - 1)).symm using 2; omega)
  exact hRow.trans hCol

theorem fixes_all_of_fixed_star (f : G ≃g G) {z : ℤ × ℤ}
    (hz : f z = z) (hstar : ∀ y, G.Adj z y → f y = y) (x : ℤ × ℤ) : f x = x :=
  fixes_of_reachable f hz hstar
    ((lattice_reachable_from_origin z).symm.trans (lattice_reachable_from_origin x))

/-- Every symmetry fixing the origin is one of the six listed coordinate permutations. -/
theorem rooted_orientations_complete (f : G ≃g G) (h0 : f (0, 0) = (0, 0)) :
    f ∈ rootedOrientations := by
  have images {u : ℤ × ℤ} (hu : G.Adj (0, 0) u) :
      f u = (0, 1) ∨ f u = (0, -1) ∨ f u = (1, 0) := by
    apply (origin_neighbours _).mp
    rw [← h0]
    exact f.map_adj_iff.mpr hu
  have ha := images ((origin_neighbours _).mpr (Or.inl rfl))
  have hb := images ((origin_neighbours _).mpr (Or.inr (Or.inl rfl)))
  have hc := images ((origin_neighbours _).mpr (Or.inr (Or.inr rfl)))
  have hab : f (0, 1) ≠ f (0, -1) :=
    fun e => (by decide : ((0, 1) : ℤ × ℤ) ≠ (0, -1)) (f.toEquiv.injective e)
  have hac : f (0, 1) ≠ f (1, 0) :=
    fun e => (by decide : ((0, 1) : ℤ × ℤ) ≠ (1, 0)) (f.toEquiv.injective e)
  have hbc : f (0, -1) ≠ f (1, 0) :=
    fun e => (by decide : ((0, -1) : ℤ × ℤ) ≠ (1, 0)) (f.toEquiv.injective e)
  have table : rootedOrientations.map originEdges =
      [((0, 1), (0, -1), (1, 0)), ((0, -1), (0, 1), (1, 0)),
       ((1, 0), (0, -1), (0, 1)), ((1, 0), (0, 1), (0, -1)),
       ((0, -1), (1, 0), (0, 1)), ((0, 1), (1, 0), (0, -1))] := by decide
  have hmem : originEdges f ∈ rootedOrientations.map originEdges := by
    rw [table]
    rcases ha with ea | ea | ea <;> rcases hb with eb | eb | eb <;>
      rcases hc with ec | ec | ec <;> simp_all [originEdges]
  obtain ⟨g, hg, hmatch⟩ := List.mem_map.mp hmem
  have hg0 := rooted_orientations_fix_origin g hg
  have heq (x : ℤ × ℤ) (hx : G.Adj (0, 0) x) : f x = g x := by
    simp only [originEdges, Prod.mk.injEq] at hmatch
    rcases (origin_neighbours _).mp hx with rfl | rfl | rfl
    · exact hmatch.1.symm
    · exact hmatch.2.1.symm
    · exact hmatch.2.2.symm
  let k := g.symm.comp f
  have k_fixed (x : ℤ × ℤ) (e : f x = g x) : k x = x := by
    change g.symm (f x) = x
    rw [e]
    exact g.toEquiv.symm_apply_apply x
  have hk (x : ℤ × ℤ) : k x = x :=
    fixes_all_of_fixed_star k (k_fixed _ (h0.trans hg0.symm))
      (fun y hy => k_fixed y (heq y hy)) x
  have hfg : f = g := by
    apply RelIso.ext
    intro x
    apply g.symm.toEquiv.injective
    exact (hk x).trans (g.toEquiv.symm_apply_apply x).symm
  exact hfg.symm ▸ hg

#print axioms fixes_radius_two
#print axioms fixes_of_isPoly
#print axioms fixes_all_of_fixed_star
#print axioms rooted_orientations_complete

end OMA.S_oeis_a392363
