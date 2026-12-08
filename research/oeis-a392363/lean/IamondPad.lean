import IamondBase
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace OMA.S_oeis_a392363

private theorem isPoly_extend_one (S : Finset (ℤ × ℤ)) (hS : IsPoly S) :
    ∃ T : Finset (ℤ × ℤ), S ⊆ T ∧ IsPoly T ∧ T.card = S.card + 1 := by
  have hconn : (G.induce (S : Set (ℤ × ℤ))).Connected := hS
  obtain ⟨⟨p, hp⟩⟩ := hconn.nonempty
  obtain ⟨q, hq, hmax⟩ := S.exists_max_image Prod.snd ⟨p, hp⟩
  let r : ℤ × ℤ := (q.1, q.2 + 1)
  have hr : r ∉ S := by
    intro hrs
    have hle := hmax r hrs
    change q.2 + 1 ≤ q.2 at hle
    omega
  have hadj : G.Adj r q := by
    rw [G, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    intro heq
    have hsnd := congrArg Prod.snd heq
    change q.2 + 1 = q.2 at hsnd
    omega
  refine ⟨insert r S, Finset.subset_insert _ _, ?_, Finset.card_insert_of_notMem hr⟩
  have hsingle : (G.induce ({r} : Set (ℤ × ℤ))).Preconnected := .of_subsingleton
  have hunion := SimpleGraph.connected_induce_union hsingle hconn.preconnected
    (Set.mem_singleton r) (show q ∈ (S : Set (ℤ × ℤ)) from hq) hadj
  unfold IsPoly
  rw [Finset.coe_insert, ← Set.singleton_union]
  exact hunion

/-- A polyiamond can be enlarged to any prescribed cardinality. -/
theorem exists_isPoly_superset_card (S : Finset (ℤ × ℤ)) (hS : IsPoly S)
    (k : ℕ) (hk : S.card ≤ k) :
    ∃ T : Finset (ℤ × ℤ), S ⊆ T ∧ IsPoly T ∧ T.card = k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => exact ⟨S, Finset.Subset.rfl, hS, by simp⟩
  | succ d ih =>
      obtain ⟨T, hST, hT, hcard⟩ := ih
      obtain ⟨U, hTU, hU, hsize⟩ := isPoly_extend_one T hT
      exact ⟨U, hST.trans hTU, hU, by omega⟩

#print axioms exists_isPoly_superset_card

end OMA.S_oeis_a392363

