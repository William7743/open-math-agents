import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R2
import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
A connected spanning graph of degree two gives a Hamiltonian cycle with the same edge set.
This criterion certifies a second cycle when the spanning graph contains a new edge.
-/

namespace SheehanCertificate

open SimpleGraph

/-- A connected graph of degree two is the edge set of a Hamiltonian cycle. -/
theorem hamiltonian_of_connected_two_regular {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hconn : F.Connected)
    (hdeg : ∀ x : V, F.degree x = 2) (v : V) :
    ∃ d : F.Walk v v, LovaszPlummerConjecture.IsHamiltonianCycle F d ∧
      ∀ e : Sym2 V, e ∈ d.edges ↔ e ∈ F.edgeSet := by
  have hcycles : F.IsCycles := by
    intro x _
    rw [Set.ncard_eq_toFinset_card']
    exact (F.card_neighborFinset_eq_degree x).trans (hdeg x)
  have hv : (F.neighborSet v).Nonempty :=
    (F.degree_pos_iff_nonempty (v := v)).mp (by simp [hdeg v])
  obtain ⟨d, hd, hs⟩ :=
    hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := F.connectedComponentMk v) (by simp) hv
  have hspan : ∀ x : V, x ∈ d.support := by
    intro x
    rw [← d.mem_verts_toSubgraph, hs, ConnectedComponent.mem_supp_iff]
    exact ConnectedComponent.sound (hconn x v)
  refine ⟨d, ⟨hd, hspan⟩, ?_⟩
  intro e
  induction e using Sym2.ind with
  | _ x y =>
    rw [← Walk.adj_toSubgraph_iff_mem_edges, mem_edgeSet]
    exact hd.adj_toSubgraph_iff_of_isCycles hcycles (d.mem_verts_toSubgraph.mpr (hspan x)) y

/-- A connected spanning graph of degree two containing a new edge certifies a second cycle. -/
theorem second_cycle_of_connected_two_factor {V : Type*} [Fintype V] [DecidableEq V]
    {G F : SimpleGraph V} [DecidableRel F.Adj] {v : V} (c : G.Walk v v)
    (hsub : F ≤ G) (hconn : F.Connected) (hdeg : ∀ x : V, F.degree x = 2)
    {e : Sym2 V} (he : e ∈ F.edgeSet) (hnew : e ∉ c.edges) :
    ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  obtain ⟨d, hd, hedges⟩ := hamiltonian_of_connected_two_regular F hconn hdeg v
  refine ⟨v, d.mapLe hsub, ⟨(Walk.isCycle_mapLe hsub).mpr hd.1, ?_⟩, ?_⟩
  · intro x
    rw [Walk.support_mapLe_eq_support]
    exact hd.2 x
  · rw [Walk.edges_mapLe_eq_edges]
    intro heq
    apply hnew
    have hmem : e ∈ d.edges.toFinset := List.mem_toFinset.mpr ((hedges e).mpr he)
    rw [heq] at hmem
    exact List.mem_toFinset.mp hmem

end SheehanCertificate

#print axioms SheehanCertificate.second_cycle_of_connected_two_factor
