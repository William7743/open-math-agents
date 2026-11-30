import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2
import SheehanNine
import SheehanOrientation

/-! The nine-vertex certificate in the exact graph and cycle definitions of `H2`. -/

namespace SheehanNine

open SimpleGraph LovaszPlummerConjecture

theorem residual_eq : graph \ redWalk.toSubgraph.spanningCoe = green := by
  ext u v
  rw [sdiff_adj, Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_iff_mem_edges, redWalk_edges]
  change ((red.Adj u v ∨ green.Adj u v) ∧ ¬ red.Adj u v) ↔ green.Adj u v
  exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, fun hr => disjoint_colors _ _ hr h⟩⟩

theorem arbitrary_index_no_switch (n : ℕ) [NeZero n] (e : Fin n ≃ V)
    (rim : ∀ x y, s(x, y) ∈ redWalk.edges ↔ ∃ i : Fin n, s(x, y) = s(e i, e (i + 1))) :
    ∀ i j : Fin n, graph.Adj (e i) (e j) → graph.Adj (e (i + 1)) (e (j + 1)) →
      s(e i, e j) ∈ redWalk.edges ∨ s(e (i + 1), e (j + 1)) ∈ redWalk.edges := by
  have hn : n = 9 := by simpa using Fintype.card_congr e
  subst n
  have hstep : ∀ i : V, e (i + 1) = e i + 1 ∨ e i = e (i + 1) + 1 := by
    intro i
    have hi := (redWalk_edges _ _).mp ((rim (e i) (e (i + 1))).mpr ⟨i, rfl⟩)
    exact ((red_adj _ _).mp hi).imp Eq.symm Eq.symm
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
  rcases SheehanOrientation.orientation 6 e hstep with forward | backward
  · exact green_no_shift (e i) (e j) hga (by simpa only [forward i, forward j] using hgb)
  · exact green_no_shift (e (i + 1)) (e (j + 1)) hgb
      (by simpa only [← backward i, ← backward j] using hga)

theorem small_cut_condition (S : Finset V) (hS : 2 ≤ S.card) (hSc : 2 ≤ Sᶜ.card)
    (hcut : ((S ×ˢ Sᶜ).filter (fun p => graph.Adj p.1 p.2)).card ≤ 4) :
    (∃ q : (graph \ redWalk.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ S) ∧
    (∃ q : (graph \ redWalk.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ) := by
  have hcard : Sᶜ.card = 9 - S.card := by simp [Finset.card_compl]
  have hlarge := nontrivial_cut_size S hS (by omega)
  have hsmall : cutSize S ≤ 4 := by simpa only [cutSize, Finset.compl_eq_univ_sdiff] using hcut
  exact (Nat.not_lt_of_ge hsmall hlarge).elim

/-- The nine-vertex graph satisfies all the hypotheses of `H2` at its specified cycle. -/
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
      (∃ q : (graph \ redWalk.toSubgraph.spanningCoe).ConnectedComponent, ∀ u ∈ q.supp, u ∈ Sᶜ)) := by
  exact ⟨graph_degree, redWalk_hamiltonian, residual_eq.symm ▸ green_not_connected,
    arbitrary_index_no_switch, small_cut_condition⟩

/-- This instance also satisfies the conclusion of `H2`. -/
theorem exact_h2_conclusion :
    ∃ (w : V) (d : graph.Walk w w), IsHamiltonianCycle graph d ∧
      d.edges.toFinset ≠ redWalk.edges.toFinset :=
  ⟨0, alternateWalk, alternateWalk_hamiltonian, alternateWalk_new_edges⟩

/-- Independence and closed domination, expressed using the given walk and its residual graph. -/
theorem exact_domination_obstruction (S : Finset V)
    (hind : ∀ u ∈ S, ∀ v ∈ S, s(u, v) ∉ redWalk.edges) :
    ¬ (∀ u : V, u ∈ S ∨ ∃ v ∈ S, (graph \ redWalk.toSubgraph.spanningCoe).Adj u v) := by
  rw [residual_eq]
  exact no_independent_dominator S fun u hu v hv hr => hind u hu v hv ((redWalk_edges u v).mpr hr)

end SheehanNine

#print axioms SheehanNine.residual_eq
#print axioms SheehanNine.arbitrary_index_no_switch
#print axioms SheehanNine.small_cut_condition
#print axioms SheehanNine.exact_h2_hypotheses
#print axioms SheehanNine.exact_h2_conclusion
#print axioms SheehanNine.exact_domination_obstruction
