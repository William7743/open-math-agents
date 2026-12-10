import Mathlib

namespace SunRows

/-- Exact cutoff in row and column coordinates for the published calculation. -/
theorem endpoint_le_iff {j i : ℕ} (hi : i < 20001) :
    10000*j^2 + i*j + j ≤ 750000000000000 ↔
      j ≤ 273860 ∨ j = 273861 ∧ i ≤ 5574 := by
  constructor
  · intro h
    by_cases hj : j ≤ 273860
    · exact Or.inl hj
    have hj' : j ≤ 273861 := by
      by_contra! hu
      have ht : 10000 * 273862^2 ≤ 10000*j^2 := by
        gcongr <;> omega
      omega
    have hje : j = 273861 := by omega
    subst j
    right
    constructor
    · rfl
    · norm_num at h
      omega
  · rintro (hj | ⟨rfl,hi'⟩)
    · calc
        _ ≤ 10000*273860^2 + 20000*273860 + 273860 := by
          have hi' : i ≤ 20000 := by omega
          gcongr
        _ ≤ _ := by decide
    · norm_num
      omega

end SunRows

#print axioms SunRows.endpoint_le_iff
