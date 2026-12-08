import OMAReductions.R_oeis_a006512_R3
import LogNormalize
import Translate

open Finset

namespace ShiftedSieve

/-- The analytic dyadic shifted-prime estimate and the actual upstream H1
are equivalent, including integer endpoints and the cutoff prime z. -/
theorem upstream_iff_analytic : OMA.R_oeis_a006512_R3.H1 ↔
    ∃ K : ℝ, 0 < K ∧ ∃ b : ℕ, ∀ z ≥ b,
      (z:ℝ)^5 ≤ K * Real.log ((z:ℝ)^5)^2 *
        (((Ioc (z^5/2-2) (z^5-2)).filter fun p : ℕ =>
          p.Prime ∧ (p+2).Coprime (Nat.factorial z)).card : ℝ) := by
  let C (z : ℕ) := ((Ioc (z^5/2-2) (z^5-2)).filter fun p : ℕ =>
    p.Prime ∧ (p+2).Coprime (Nat.factorial z)).card
  change OMA.R_oeis_a006512_R3.H1 ↔ ∃ K : ℝ, 0 < K ∧ ∃ b : ℕ, ∀ z ≥ b,
    (z:ℝ)^5 ≤ K * Real.log ((z:ℝ)^5)^2 * (C z : ℝ)
  rw [← lowerBound_iff C]
  constructor
  · rintro ⟨a,b,ha,h⟩
    refine ⟨a,max b 2,ha,fun z hz => ?_⟩
    have h2 : 2 ≤ z := (le_max_right ..).trans hz
    have he := h z ((le_max_left ..).trans hz)
    simpa [C, roughCount_eq_shiftedPrimeCount z h2] using he
  · rintro ⟨a,b,ha,h⟩
    refine ⟨a,max b 2,ha,fun z hz => ?_⟩
    have h2 : 2 ≤ z := (le_max_right ..).trans hz
    simpa [C,roughCount_eq_shiftedPrimeCount z h2] using h z ((le_max_left ..).trans hz)

end ShiftedSieve
#print axioms ShiftedSieve.upstream_iff_analytic
