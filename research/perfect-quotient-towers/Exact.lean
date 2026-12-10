import StrictCover
import Bridge
import Stationary

/-! Equivalence of the strict tower criterion and the actual upstream word hypothesis. -/

namespace PerfectTower

open OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1

theorem bounded_case : H1 := OMA.Stationary.exists_common_cover

theorem tower_words_iff_strict_subgroups :
    OMA.R_arxiv_2309_16252_R1_H1_R2.H2 ↔ H2 := by
  constructor
  · intro h d hd T eligible _ q hq
    exact (words_iff_compatible_subgroup T q hq).mp
      (h d hd T eligible (fun k => ⟨q k,hq k⟩))
  · exact main bounded_case

end PerfectTower

#print axioms PerfectTower.bounded_case
#print axioms PerfectTower.tower_words_iff_strict_subgroups

