import GreenTransfer
import GreenReduction

/-! The parent implies both representation-count bounds. -/
namespace GreenReverse
open Filter Finset
open scoped Pointwise Classical

private theorem count_targets (hp : OMA.R_Green61_green_61_R1.H1) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ B C : Finset ℕ,
      (∀ i ∈ range ((n+1)/2), i*(i+1)/2 ∈ B+C) →
      ∀ (P : ℕ → Prop) [DecidablePred P],
        (((range ((n+1)/2)).filter P).card : ℝ) ≤ (n:ℝ)^δ*((B.card:ℝ)+C.card) := by
  filter_upwards [GreenTransfer.exact_frontier.mp hp δ hd, eventually_ge_atTop 1]
    with n hh hn B C hc P _
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : GreenTriangle.TriCover n B C := by
    intro i hi
    exact hc i (mem_range.mpr (by omega))
  have hlen : ((range ((n+1)/2)).filter P).card ≤ n :=
    (card_filter_le ..).trans (by rw [card_range]; omega)
  calc
    _ ≤ (n:ℝ) := by exact_mod_cast hlen
    _ = (n:ℝ)^δ*(n:ℝ)^(1-δ) := by
      rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hh B C ht) (by positivity)

theorem exact_reduction :
    OMA.R_Green61_green_61_R1.H1 ↔
      OMA.R_Green61_green_61_R1_H1_R2.H1 ∧ OMA.R_Green61_green_61_R1_H1_R2.H2 := by
  constructor
  · intro hp
    constructor <;> intro δ hd <;>
      filter_upwards [count_targets hp δ hd] with n hh B C I t hc _ _ <;> exact hh B C hc _
  · rintro ⟨h₁,h₂⟩
    exact OMA.R_Green61_green_61_R1_H1_R2.main h₁ h₂

end GreenReverse
#print axioms GreenReverse.exact_reduction