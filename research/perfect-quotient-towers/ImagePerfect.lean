import Mathlib

namespace OMA.R_arxiv_2309_16252_R3

/-- The commutator-word equations in `arxiv-2309.16252.R1.lean` (`H2`, credited to
@ilpoli) make the image of any solution finitely generated and perfect. -/
theorem image_fg_perfect {G : Type*} [Group G] {n : ℕ}
    (f : FreeGroup (Fin n) →* G) (w : Fin n → commutator (FreeGroup (Fin n)))
    (hw : ∀ i, f (FreeGroup.of i) = f (w i).val) :
    Group.FG f.range ∧ commutator f.range = ⊤ := by
  refine ⟨inferInstance, ?_⟩
  have map_comm : (commutator (FreeGroup (Fin n))).map f.rangeRestrict =
      commutator f.range := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr f.rangeRestrict_surjective,
      ← commutator_def]
  have hgen : Subgroup.closure (Set.range (FreeGroup.of : Fin n → FreeGroup (Fin n))) ≤
      (commutator f.range).comap f.rangeRestrict := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change f.rangeRestrict (FreeGroup.of i) ∈ commutator f.range
    rw [← map_comm]
    exact Subgroup.mem_map.mpr ⟨(w i).val, (w i).property, Subtype.ext (hw i).symm⟩
  rw [FreeGroup.closure_range_of, ← Subgroup.map_le_iff_le_comap,
    Subgroup.map_top_of_surjective _ f.rangeRestrict_surjective] at hgen
  exact top_le_iff.mp hgen

#print axioms image_fg_perfect

end OMA.R_arxiv_2309_16252_R3
