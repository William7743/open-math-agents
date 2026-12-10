import Criterion
import Small

/-! Exact equivalence with the assigned prime-power coverage problem. -/

namespace PolygonalDigits
open OeisA160324
open OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1

theorem finite_part : H1 := fun _ h hmax => small_coverage h hmax

theorem prime_powers_iff_large_digits :
    OMA.R_OeisA160324_conjecture3_R1_H2_R1.H1 ↔ H2 := by
  constructor
  · intro h p e hp he _
    obtain ⟨n,hn⟩ := h p e hp he
    obtain ⟨s,hs⟩ := occurs_in_prefix n
    refine ⟨s,Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr hs,?_⟩⟩
    exact (stable_prefix s n hs).trans hn
  · exact main finite_part

end PolygonalDigits

#print axioms PolygonalDigits.finite_part
#print axioms PolygonalDigits.prime_powers_iff_large_digits

