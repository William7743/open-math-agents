import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2
import SheehanTen
import SheehanOrientation
import Mathlib.Data.Fintype.Powerset

/-! The ten-vertex certificate in the exact graph and cycle definitions of `H2`. -/

namespace SheehanTen

open SimpleGraph LovaszPlummerConjecture

/-- The cycle `0,1,…,9,0` in the union graph. -/
def redWalk : graph.Walk 0 0 :=
  .cons (v := 1) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (by decide) .nil

theorem redWalk_hamiltonian : IsHamiltonianCycle graph redWalk := by
  constructor
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    decide
  · decide

theorem redWalk_edges (u v : V) : s(u, v) ∈ redWalk.edges ↔ red.Adj u v :=
  (by decide : ∀ u v : V, s(u, v) ∈ redWalk.edges ↔ red.Adj u v) u v

theorem redWalk_edgeFinset : redWalk.edges.toFinset = red.edgeFinset := by decide

theorem residual_eq : graph \ redWalk.toSubgraph.spanningCoe = green := by
  ext u v
  rw [sdiff_adj, Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges, redWalk_edges]
  change ((red.Adj u v ∨ green.Adj u v) ∧ ¬ red.Adj u v) ↔ green.Adj u v
  exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, fun hr => disjoint_colors _ _ hr h⟩⟩

theorem graph_degree : ∀ u, graph.degree u = 4 := by decide

private theorem green_preserves_parity : ∀ u v : V,
    green.Adj u v → u.val % 2 = v.val % 2 := by decide

private theorem green_walk_preserves_parity {u v : V} (p : green.Walk u v) :
    u.val % 2 = v.val % 2 := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (green_preserves_parity _ _ h).trans ih

theorem green_not_connected : ¬ green.Connected := by
  intro hc
  obtain ⟨p⟩ := hc 0 1
  have h := green_walk_preserves_parity p
  exact (by decide : ¬ ((0 : V).val % 2 = (1 : V).val % 2)) h

theorem green_no_shift : ∀ u v : V, green.Adj u v → ¬ green.Adj (u + 1) (v + 1) :=
  by decide

theorem arbitrary_index_no_switch (n : ℕ) [NeZero n] (e : Fin n ≃ V)
    (rim : ∀ x y, s(x, y) ∈ redWalk.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) :
    ∀ i j : Fin n, graph.Adj (e i) (e j) → graph.Adj (e (i + 1)) (e (j + 1)) →
      s(e i, e j) ∈ redWalk.edges ∨ s(e (i + 1), e (j + 1)) ∈ redWalk.edges := by
  have hn : n = 10 := by simpa using Fintype.card_congr e
  subst n
  have hstep : ∀ i : V, e (i + 1) = e i + 1 ∨ e i = e (i + 1) + 1 := by
    intro i
    have hi := (redWalk_edges _ _).mp ((rim (e i) (e (i + 1))).mpr ⟨i, rfl⟩)
    change e i + 1 = e (i + 1) ∨ e (i + 1) + 1 = e i at hi
    exact hi.imp Eq.symm Eq.symm
  intro i j ha hb
  by_cases hc : s(e i, e j) ∈ redWalk.edges
  · exact Or.inl hc
  by_cases hd : s(e (i + 1), e (j + 1)) ∈ redWalk.edges
  · exact Or.inr hd
  exfalso
  have hga := (show red.Adj (e i) (e j) ∨ green.Adj (e i) (e j) from ha).resolve_left
    (fun h => hc ((redWalk_edges _ _).mpr h))
  have hgb := (show red.Adj (e (i + 1)) (e (j + 1)) ∨
      green.Adj (e (i + 1)) (e (j + 1)) from hb).resolve_left
    (fun h => hd ((redWalk_edges _ _).mpr h))
  rcases SheehanOrientation.orientation 7 e hstep with forward | backward
  · exact green_no_shift (e i) (e j) hga (by simpa only [forward i, forward j] using hgb)
  · exact green_no_shift (e (i + 1)) (e (j + 1)) hgb
      (by simpa only [← backward i, ← backward j] using hga)

theorem nontrivial_cut_size : ∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
    4 < ((S ×ˢ Sᶜ).filter (fun p => graph.Adj p.1 p.2)).card := by
  decide +kernel

theorem small_cut_condition (S : Finset V) (hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card)
    (hcut : ((S ×ˢ Sᶜ).filter (fun p => graph.Adj p.1 p.2)).card ≤ 4) :
    (∃ q : (graph \ redWalk.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∧
    (∃ q : (graph \ redWalk.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ) :=
  (Nat.not_lt_of_ge hcut (nontrivial_cut_size S hS hSc)).elim

/-- The ten-vertex graph satisfies all the hypotheses of `H2` at its specified cycle. -/
theorem exact_h2_hypotheses :
    (∀ u, graph.degree u = 4) ∧
    IsHamiltonianCycle graph redWalk ∧
    ¬ (graph \ redWalk.toSubgraph.spanningCoe).Connected ∧
    (∀ (n : ℕ) [NeZero n] (e : Fin n ≃ V),
      (∀ x y, s(x, y) ∈ redWalk.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) →
      ∀ i j : Fin n, graph.Adj (e i) (e j) → graph.Adj (e (i + 1)) (e (j + 1)) →
        s(e i, e j) ∈ redWalk.edges ∨ s(e (i + 1), e (j + 1)) ∈ redWalk.edges) ∧
    (∀ S : Finset V, 2 ≤ S.card → 2 ≤ Sᶜ.card →
      ((S ×ˢ Sᶜ).filter (fun p => graph.Adj p.1 p.2)).card ≤ 4 →
      (∃ q : (graph \ redWalk.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∧
      (∃ q : (graph \ redWalk.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ)) :=
  ⟨graph_degree, redWalk_hamiltonian, residual_eq.symm ▸ green_not_connected,
    arbitrary_index_no_switch, small_cut_condition⟩

theorem exact_second_uses_at_least_four {a : V} (p : graph.Walk a a)
    (hp : IsHamiltonianCycle graph p) (hsecond : p.edges.toFinset ≠ redWalk.edges.toFinset) :
    4 ≤ greensUsed p := by
  apply second_hamiltonian_walk_uses_at_least_four p
  · refine ⟨hp.1, hp.1.isPath_tail.isHamiltonian_of_mem ?_⟩
    intro x
    by_cases h : x = a
    · subst x
      exact p.tail.end_mem_support
    · have hx := hp.2 x
      rw [← Walk.cons_support_tail hp.1.not_nil, List.mem_cons] at hx
      exact hx.resolve_left h
  · rwa [redWalk_edgeFinset] at hsecond

theorem exact_four_chord_witness :
    ∃ (w : V) (d : graph.Walk w w), IsHamiltonianCycle graph d ∧
      d.edges.toFinset ≠ redWalk.edges.toFinset ∧ greensUsed d = 4 := by
  obtain ⟨hd, hdiff, hcount⟩ := alternateWalk_uses_four
  exact ⟨0, alternateWalk, ⟨hd.isCycle, hd.mem_support⟩, redWalk_edgeFinset.symm ▸ hdiff, hcount⟩

end SheehanTen

#print axioms SheehanTen.residual_eq
#print axioms SheehanTen.arbitrary_index_no_switch
#print axioms SheehanTen.nontrivial_cut_size
#print axioms SheehanTen.exact_h2_hypotheses
#print axioms SheehanTen.exact_second_uses_at_least_four
#print axioms SheehanTen.exact_four_chord_witness
