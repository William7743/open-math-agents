import OMAReductions.R_oeis_a000330_R3_H1_R3_H1_R1
import Elliptic

/-! Exact equivalence for the three exceptional targets in the upstream reduction. -/

namespace PyramidCases
open OMA
open OMA.S_oeis_a000330

theorem three_exceptions_iff :
    R_oeis_a000330_R3_H1_R3.H1 ↔
      R_oeis_a000330_R3_H1_R3_H1_R1.H1 ∧ R_oeis_a000330_R3_H1_R3_H1_R1.H2 := by
  constructor
  · intro h
    exact ⟨(PyramidCurve.represented_iff_curve (z := 5323) (by decide)).mp
        (h 5323 (by decide)),
      (PyramidCurve.represented_iff_curve (z := 8782) (by decide)).mp
        (h 8782 (by decide))⟩
  · rintro ⟨h₁, h₂⟩
    exact R_oeis_a000330_R3_H1_R3_H1_R1.main h₁ h₂

end PyramidCases

#print axioms PyramidCases.three_exceptions_iff

