import OMAReductions.R_Erdos1178_erdos_1178_R2_H2_R1

-- Credit: @William7743
-- Subfamily cover lemma adapted from https://github.com/lefttosolve2/open-math-agents/blob/a6d343af9c0d32aa5637950da6c97ae1b88d4a1a/reductions/Erdos1178.erdos_1178.R1.H3.R1.H2.R1.lean

section

open Finset
open scoped BigOperators

namespace BESIncrement

-- From @zainhash, OMA reduction Erdos1178.erdos_1178.R1.H3.R1.H2.R1.
private theorem compact_contains_of_subfamily {n e v : ℕ} {G A : Finset (Finset (Fin n))}
    (hAG : A ⊆ G) (he : e ≤ A.card) (hspan : (A.biUnion id).card ≤ v)
    (hn : v ≤ n) : G.ContainsSubgraph v e := by
  classical
  obtain ⟨S, hAS, hS⟩ := exists_superset_card_eq hspan (by simpa using hn)
  refine ⟨S, hS, he.trans (card_le_card ?_)⟩
  intro a ha
  exact mem_filter.mpr ⟨hAG ha, fun x hx => hAS (mem_biUnion.mpr ⟨a, ha, hx⟩)⟩

/-- An edge outside a compact block is disjoint from its vertex support. -/
theorem compact_disjoint {n r e v : ℕ} {G t : Finset (Finset (Fin n))}
    (hu : G.IsUniform r) (hr : 3 ≤ r)
    (hn : v + (r - 2) ≤ n) (hfree : ¬ G.ContainsSubgraph (v + (r - 2)) (e + 1))
    (htG : t ⊆ G) (ht : t.card = e) (hspan : (t.biUnion id).card < v)
    {b : Finset (Fin n)} (hbG : b ∈ G) (hbt : b ∉ t) :
    Disjoint (t.biUnion id) b := by
  classical
  refine disjoint_left.mpr fun x hxt hxb => ?_
  apply hfree
  refine compact_contains_of_subfamily (insert_subset hbG htG) ?_ ?_ hn
  · rw [card_insert_of_notMem hbt, ht]
  · have hi : 0 < ((t.biUnion id) ∩ b).card :=
      card_pos.mpr ⟨x, mem_inter.mpr ⟨hxt, hxb⟩⟩
    have hcard := card_union_add_card_inter (t.biUnion id) b
    rw [hu b hbG] at hcard
    rw [biUnion_insert, id_eq, union_comm]
    omega

/-- Edge-disjoint compact blocks in a forbidden-extension hypergraph use at most
`e * n` edges in total. -/
theorem compact_bound {n r e v : ℕ} {G : Finset (Finset (Fin n))}
    {B : Finset (Finset (Finset (Fin n)))}
    (hu : G.IsUniform r) (hr : 3 ≤ r) (he : 3 ≤ e)
    (hn : v + (r - 2) ≤ n) (hfree : ¬ G.ContainsSubgraph (v + (r - 2)) (e + 1))
    (hdisj : (B : Set (Finset (Finset (Fin n)))).Pairwise Disjoint)
    (hBG : B.biUnion id ⊆ G)
    (hB : ∀ t ∈ B, t.card = e ∧ (t.biUnion id).card < v) :
    (B.biUnion id).card ≤ e * n := by
  classical
  have hsub {t : Finset (Finset (Fin n))} (ht : t ∈ B) : t ⊆ G :=
    fun b hb => hBG (mem_biUnion.mpr ⟨t, ht, hb⟩)
  have hsv : (B : Set (Finset (Finset (Fin n)))).PairwiseDisjoint
      (fun t => t.biUnion id) := by
    intro t ht u hU htu
    refine disjoint_left.mpr fun x hxt hxu => ?_
    obtain ⟨b, hbu, hxb⟩ := mem_biUnion.mp hxu
    have hbt : b ∉ t := fun hb => disjoint_left.mp (hdisj ht hU htu) hb hbu
    exact disjoint_left.mp
      (compact_disjoint hu hr hn hfree (hsub ht) (hB t ht).1 (hB t ht).2
        (hsub hU hbu) hbt) hxt hxb
  have hpositive (t : Finset (Finset (Fin n))) (ht : t ∈ B) :
      1 ≤ (t.biUnion id).card := by
    have htc := (hB t ht).1
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < t.card by omega)
    have hbc := hu b (hsub ht hb)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < b.card by omega)
    exact card_pos.mpr ⟨x, mem_biUnion.mpr ⟨b, hb, hx⟩⟩
  have hblocks : B.card ≤ n := calc
    B.card = ∑ _t ∈ B, (1 : ℕ) := by simp
    _ ≤ ∑ t ∈ B, (t.biUnion id).card := sum_le_sum hpositive
    _ = (B.biUnion (fun t => t.biUnion id)).card := (card_biUnion hsv).symm
    _ ≤ n := by simpa using card_le_univ (B.biUnion (fun t => t.biUnion id))
  calc
    (B.biUnion id).card ≤ ∑ t ∈ B, t.card := card_biUnion_le
    _ = ∑ _t ∈ B, e := sum_congr rfl (fun t ht => (hB t ht).1)
    _ = e * B.card := by simp [Nat.mul_comm]
    _ ≤ e * n := Nat.mul_le_mul_left e hblocks

end BESIncrement

end

theorem OMA.solution : OMA.R_Erdos1178_erdos_1178_R2_H2_R1.H1 := by
  intro r e n hr he
  dsimp only
  intro hn G hu hf B hd hBG hb
  exact BESIncrement.compact_bound hu hr he hn hf hd hBG hb
