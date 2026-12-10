import Elliptic

/-! Residue restrictions on the pair gaps of square-pyramidal triples. -/

namespace PyramidSieve

open OMA.S_oeis_a000330

private abbrev P := generalizedPolygonalPyramidal 4

/-- If `p` divides the first pair gap, the third index alone contributes
`24 * z` modulo `p` in odd coordinates. -/
theorem cubic_of_gap_dvd (p : ℕ) {a b c z : ℤ}
    (h : z = P a + P b + P c) (hd : (p : ℤ) ∣ a + b + 1) :
    ∃ x : ZMod p, x ^ 3 - x = 24 * (z : ZMod p) := by
  have hpoly := (PyramidCurve.triple_polynomial a b c)
  rw [← h] at hpoly
  have hgap := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b + 1) p).mpr hd
  have hmod := congrArg (fun n : ℤ => (n : ZMod p)) hpoly
  push_cast at hgap hmod
  exact ⟨2 * (c : ZMod p) + 1, by simpa [hgap] using hmod.symm⟩

private theorem not_dvd_of_no_cubic_residue (p : ℕ) {a b c z : ℤ}
    (h : z = P a + P b + P c)
    (hresidue : ∀ x : ZMod p, x ^ 3 - x ≠ 24 * (z : ZMod p)) :
    ¬ (p : ℤ) ∣ a + b + 1 := by
  intro hd
  obtain ⟨x, hx⟩ := cubic_of_gap_dvd p h hd
  exact hresidue x hx

/-- For either target, no listed prime divides the gap in any chosen pair of
indices. Permuting the indices gives the same restrictions on the other pairs. -/
theorem gap_prime_exclusions {a b c z : ℤ} (hz : z = 5323 ∨ z = 8782)
    (h : z = P a + P b + P c) :
    ¬ (5 : ℤ) ∣ a + b + 1 ∧ ¬ (7 : ℤ) ∣ a + b + 1 ∧
    ¬ (13 : ℤ) ∣ a + b + 1 ∧ ¬ (17 : ℤ) ∣ a + b + 1 ∧
    ¬ (23 : ℤ) ∣ a + b + 1 ∧ ¬ (31 : ℤ) ∣ a + b + 1 := by
  rcases hz with rfl | rfl <;>
    exact ⟨not_dvd_of_no_cubic_residue 5 h (by decide +kernel),
      not_dvd_of_no_cubic_residue 7 h (by decide +kernel),
      not_dvd_of_no_cubic_residue 13 h (by decide +kernel),
      not_dvd_of_no_cubic_residue 17 h (by decide +kernel),
      not_dvd_of_no_cubic_residue 23 h (by decide +kernel),
      not_dvd_of_no_cubic_residue 31 h (by decide +kernel)⟩

end PyramidSieve

#print axioms PyramidSieve.cubic_of_gap_dvd
#print axioms PyramidSieve.gap_prime_exclusions
