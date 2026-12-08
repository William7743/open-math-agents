import IamondBase
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace OMA.S_oeis_a392363

/-- A polyiamond of at least two cells can lose a cell other than the specified
root, while remaining connected. The deleted cell has a neighbor left in the set. -/
theorem exists_erase_isPoly {S : Finset (ℤ × ℤ)} (hS : IsPoly S)
    (hcard : 1 < S.card) {root : ℤ × ℤ} (hroot : root ∈ S) :
    ∃ v ∈ S, v ≠ root ∧ IsPoly (S.erase v) ∧
      ∃ w ∈ S.erase v, G.Adj v w := by
  classical
  let V := ↥(S : Set (ℤ × ℤ))
  let H := G.induce (S : Set (ℤ × ℤ))
  let r : V := ⟨root, hroot⟩
  let : Fintype V := inferInstance
  have hV : 1 < Fintype.card V := by simpa [V] using hcard
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  obtain ⟨T, hT, ht⟩ := (show H.Connected from hS).exists_isTree_le
  let : DecidableRel T.Adj := Classical.decRel _
  obtain ⟨x, y, hxy, hx, hy⟩ := ht.exists_ne_and_degree_eq_one
  have hleaf : ∃ v : V, v ≠ r ∧ T.degree v = 1 := by
    by_cases hxr : x = r
    · exact ⟨y, fun hyr => hxy (hxr.trans hyr.symm), hy⟩
    · exact ⟨x, hxr, hx⟩
  obtain ⟨v, hvr, hv⟩ := hleaf
  have hvr' : v.val ≠ root := fun h => hvr (Subtype.ext h)
  have hC : (H.induce ({v} : Set V)ᶜ).Connected :=
    (ht.connected.induce_compl_singleton_of_degree_eq_one hv).mono
      (fun _ _ h => hT h)
  let f : H.induce ({v} : Set V)ᶜ →g G.induce ((S.erase v.val : Finset _) : Set _) :=
    { toFun := fun w => ⟨w.val.val, Finset.mem_erase.mpr
        ⟨fun h => w.property (Set.mem_singleton_iff.mpr (Subtype.ext h)), w.val.property⟩⟩
      map_rel' := fun h => h }
  have hf : Function.Surjective f := by
    intro w
    have hw := Finset.mem_erase.mp w.property
    exact ⟨⟨⟨w.val, hw.2⟩, fun h => hw.1 (congrArg Subtype.val
      (Set.mem_singleton_iff.mp h))⟩, rfl⟩
  obtain ⟨w, hvw, _⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hv)
  exact ⟨v.val, v.property, hvr', hC.map f hf,
    w.val, Finset.mem_erase.mpr
      ⟨fun h => T.ne_of_adj hvw (Subtype.ext h).symm, w.property⟩, hT hvw⟩

#print axioms exists_erase_isPoly

end OMA.S_oeis_a392363
