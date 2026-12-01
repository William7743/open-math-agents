import GreenEstimate
import GreenExponent

/-! The two-thirds lower bound for any additive basis of the first n squares. -/
namespace GreenLower
open Filter Finset
open scoped Pointwise

theorem two_thirds (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
      (Icc 1 n).image (·^2) ⊆ A+A → (n : ℝ)^(2/3-ε) ≤ A.card := by
  obtain ⟨C,hC,h⟩ := GreenEstimate.real_bound ε hε
  filter_upwards [eventually_ge_atTop 1, GreenExponent.eventually_invert ε hε C hC]
    with n hn hinv A hcov
  exact hinv A.card (h n hn A hcov)

end GreenLower
#print axioms GreenLower.two_thirds