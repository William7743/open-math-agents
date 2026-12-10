import FourTerms

/-! Positive pair gaps and integral points for the signed square pyramidal problem. -/

namespace PyramidCurve
open OMA.S_oeis_a000330
private abbrev P := generalizedPolygonalPyramidal 4

theorem pair_polynomial (a b : ℤ) :
    12 * (P a + P b) = (a+b+1) * ((a+b+1)^2 - 1 + 3*(a-b)^2) := by
  linear_combination 2 * PyramidFour.six_mul a + 2 * PyramidFour.six_mul b

theorem triple_polynomial (a b c : ℤ) :
    24*(P a + P b + P c) = (2*c+1)^3 - (2*c+1) +
        2*(a+b+1)*((a+b+1)^2-1) + 6*(a+b+1)*(a-b)^2 := by
  linear_combination 2 * pair_polynomial a b + 4 * PyramidFour.six_mul c

private theorem gap_pos_of_pair_pos {a b : ℤ} (h : 0 < P a + P b) : 0 < a+b+1 := by
  by_contra! hgap
  rcases eq_or_lt_of_le hgap with he | hl
  · have H := pair_polynomial a b
    rw [he] at H
    linarith
  · have h1 : 1 ≤ (a+b+1)^2 := by nlinarith [sq_nonneg (a+b+2)]
    have hfac : 0 ≤ (a+b+1)^2-1+3*(a-b)^2 := by nlinarith [sq_nonneg (a-b)]
    have HH := mul_nonpos_of_nonpos_of_nonneg hgap hfac
    rw [← pair_polynomial] at HH
    linarith

/-- A positive target always has a presentation with a positive first pair gap. -/
theorem reorder_positive {z : ℤ} (hz : 0 < z)
    (h : ∃ a b c : ℤ, z = P a + P b + P c) :
    ∃ a b c : ℤ, 0 < a+b+1 ∧ z = P a + P b + P c := by
  obtain ⟨a,b,c,h⟩ := h
  by_cases hab : 0 < P a + P b
  · exact ⟨a,b,c,gap_pos_of_pair_pos hab,h⟩
  by_cases hac : 0 < P a + P c
  · exact ⟨a,c,b,gap_pos_of_pair_pos hac,by linarith⟩
  have hbc : 0 < P b + P c := by linarith
  exact ⟨b,c,a,gap_pos_of_pair_pos hbc,by linarith⟩

/-- Integral point on a short Weierstrass model, with the residue
conditions needed to recover three integer indices. -/
def OnGapCurve (z d U V : ℤ) : Prop :=
  let D := -6*d
  V^2 = U^3 - D^2*U + D^3*(2*d*(d^2-1)-24*z) ∧
  D ∣ U ∧ D^2 ∣ V ∧ Odd (U/D) ∧ Even (d-1+V/D^2)

theorem represented_iff_curve {z : ℤ} (hz : 0 < z) :
    (∃ a b c : ℤ, z = P a + P b + P c) ↔
    ∃ d U V : ℤ, 0 < d ∧ OnGapCurve z d U V := by
  constructor
  · intro h
    obtain ⟨a,b,c,hpos,he⟩ := reorder_positive hz h
    let d := a+b+1
    let D := -6*d
    let X := 2*c+1
    let v := a-b
    have hd : D ≠ 0 := by dsimp [D,d]; omega
    have hd2 : D^2 ≠ 0 := pow_ne_zero _ hd
    have hpoly : D*v^2 = X^3-X + (2*d*(d^2-1)-24*z) := by
      dsimp [D,d,v,X]
      rw [he]
      linear_combination triple_polynomial a b c
    refine ⟨d,D*X,D^2*v,hpos,?_⟩
    change (D^2*v)^2 = (D*X)^3-D^2*(D*X)+D^3*(2*d*(d^2-1)-24*z) ∧ _
    refine ⟨?_, ⟨X,rfl⟩, ⟨v,rfl⟩, ?_, ?_⟩
    · linear_combination D^3*hpoly
    · change Odd ((D*X)/D)
      rw [Int.mul_ediv_cancel_left _ hd]
      exact ⟨c,rfl⟩
    · change Even (d-1+(D^2*v)/D^2)
      rw [Int.mul_ediv_cancel_left _ hd2]
      exact ⟨a,by dsimp [d,v]; ring⟩
  · rintro ⟨d,U,V,hpos,h⟩
    let D := -6*d
    have hd : D ≠ 0 := by dsimp [D]; omega
    have hd2 : D^2 ≠ 0 := pow_ne_zero _ hd
    change V^2=U^3-D^2*U+D^3*(2*d*(d^2-1)-24*z) ∧ D ∣ U ∧ D^2 ∣ V ∧ Odd (U/D) ∧ Even (d-1+V/D^2) at h
    obtain ⟨hc,⟨X,rfl⟩,⟨v,rfl⟩,hX,hv⟩ := h
    rw [Int.mul_ediv_cancel_left _ hd] at hX
    rw [Int.mul_ediv_cancel_left _ hd2] at hv
    obtain ⟨c,hcX⟩ := hX
    obtain ⟨a,ha⟩ := hv
    let b := d-1-a
    have hab : a+b+1=d := by dsimp [b]; ring
    have hsv : a-b=v := by dsimp [b]; omega
    have hzero : D^3 * (D*v^2-(X^3-X+(2*d*(d^2-1)-24*z)))=0 := by linear_combination hc
    have hrel := (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hd)
    have hh := triple_polynomial a b c
    rw [hab,hsv,← hcX] at hh
    refine ⟨a,b,c,?_⟩
    dsimp [D] at hrel
    linarith

/-- The discriminant factor of the model cannot vanish. -/
theorem discriminant_factor_ne_zero (z d : ℤ) (hd : d ≠ 0) :
    4 * (-(-6*d)^2)^3 + 27 * ((-6*d)^3*(2*d*(d^2-1)-24*z))^2 ≠ 0 := by
  let C := 2*d*(d^2-1)-24*z
  have hC : 27*C^2-4 ≠ 0 := by omega
  have hD : -6*d ≠ 0 := mul_ne_zero (by decide) hd
  have hfac : 4 * (-(-6*d)^2)^3 + 27 * ((-6*d)^3*(2*d*(d^2-1)-24*z))^2 =
      (-6*d)^6 * (27*C^2-4) := by dsimp [C]; ring
  rw [hfac]
  exact mul_ne_zero (pow_ne_zero _ hD) hC

end PyramidCurve

#print axioms PyramidCurve.represented_iff_curve
#print axioms PyramidCurve.discriminant_factor_ne_zero

