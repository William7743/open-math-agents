import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2
import TateStructure

/-! Relate the merged weakBSD product-growth condition to the 2-adic Tate module rank. -/

namespace BSDComparison

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1 renaming
  H3 → ProductGrowth
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1 (card_quotient_range_nsmul_pow_succ)
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2 renaming
  H1 → MordellWeilFinite, H2 → ShaTwoFinite, H3 → StableTorsionComparison, main → productGrowth
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2 (eventual_growth)

/-- Comparing the product-growth slope against the algebraic slopes determines the order. -/
theorem r2_of_r1 (mw : MordellWeilFinite) (fin : ShaTwoFinite) (h : ProductGrowth) :
    StableTorsionComparison := by
  intro E hE
  let _ : Module.Finite ℤ E.Point := mw E
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  let D (n : ℕ) := Nat.card
    (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
  let s (n : ℕ) := Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  let r := Module.finrank ℤ E.Point
  let d := Nat.log 2 (Nat.card V)
  obtain ⟨L, a, hL, ha, P, hP⟩ := h E
  obtain ⟨M, hM⟩ := card_quotient_range_nsmul_pow_succ (A := E.Point)
  obtain ⟨N, hN⟩ := eventual_growth (fin E)
  let n := max P (max M N)
  have hD : D (n + 1) = 2 ^ r * D n :=
    hM n ((le_max_left M N).trans (le_max_right P (max M N)))
  have hs : s (n + 1) = 2 ^ d * s n :=
    (hN n ((le_max_right M N).trans (le_max_right P (max M N)))).2
  obtain ⟨hpos, hgrowth⟩ := hP n (le_max_left P (max M N))
  change D n * s n ≠ 0 at hpos
  change D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n) at hgrowth
  have hpow : 2 ^ a = 2 ^ (r + d) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hpos)
    calc
      2 ^ a * (D n * s n) = D (n + 1) * s (n + 1) := hgrowth.symm
      _ = 2 ^ (r + d) * (D n * s n) := by rw [hD, hs, pow_add]; ring
  have har : a = r + d := Nat.pow_right_injective (le_refl 2) hpow
  exact ⟨L, hL, har ▸ ha⟩

/-- The analytic order is the Mordell-Weil rank plus the 2-adic Tate module rank of Sha. -/
def TateRankComparison : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 =
        ((Module.finrank ℤ E.Point + TateStructure.rank E.tateShafarevich : ℕ) : WithTop ℤ)

theorem r2_iff_tateRank (fin : ShaTwoFinite) :
    StableTorsionComparison ↔ TateRankComparison := by
  constructor
  · intro h E hE
    let _ : Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} := fin E
    obtain ⟨L, hL, horder⟩ := h E
    rw [TateStructure.log_stable E.tateShafarevich] at horder
    exact ⟨L, hL, horder⟩
  · intro h E hE
    let _ : Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} := fin E
    obtain ⟨L, hL, horder⟩ := h E
    rw [← TateStructure.log_stable E.tateShafarevich] at horder
    exact ⟨L, hL, horder⟩

theorem main (mw : MordellWeilFinite) (fin : ShaTwoFinite) :
    ProductGrowth ↔ TateRankComparison :=
  ⟨fun h => (r2_iff_tateRank fin).mp (r2_of_r1 mw fin h),
   fun h => productGrowth mw fin ((r2_iff_tateRank fin).mpr h)⟩

end BSDComparison

#print axioms BSDComparison.r2_of_r1
#print axioms BSDComparison.r2_iff_tateRank
#print axioms BSDComparison.main
