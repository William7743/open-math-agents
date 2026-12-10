import Criterion
import Certificate20Modular

/-! The finite hypothesis has a kernel proof, so the infinite covering test is exact. -/
namespace QuadCover
open OMA.R_OeisA236511_conjecture_R1_H2_R1_H2_R1

theorem finite_part : H1 := Certificate20.even_split_five

theorem tail_of_parent (h : OMA.R_OeisA236511_conjecture_R1_H2_R1.H2) : H2 := by
  intro n hn he
  have hop : oddParts n := h n (by omega) he
  obtain ⟨t,ht,⟨h₁,h₂,h₃,h₄⟩,hm⟩ := split_iff_cover.mp (of_oddParts hop)
  exact ⟨t,ht,h₁,h₂,h₃,h₄,hm⟩

theorem parent_iff_tail : OMA.R_OeisA236511_conjecture_R1_H2_R1.H2 ↔ H2 :=
  ⟨tail_of_parent, main finite_part⟩

end QuadCover

#print axioms QuadCover.finite_part
#print axioms QuadCover.parent_iff_tail
