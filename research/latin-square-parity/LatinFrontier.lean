import BridgeOfficial
import LatinOrderRange

namespace LatinBridge

open OMA.S_opg_even_vs_odd_latin_squares
open AlonTarsiOrders

/-- The two fibers counted by the desk's H3, at order m+1. -/
abbrev ReducedCountsDiffer (m : ℕ) : Prop :=
  let R := {L : LatinSquare (m + 1) // (∀ j, L.val 0 j = j) ∧ ∀ i, L.val i 0 = i}
  Nat.card {L : R // sign L.val = 1} ≠ Nat.card {L : R // sign L.val = -1}

/-- Strictly arithmetic certificate to apply Juenemann, Theorem 1.1. -/
def GapThree (n : ℕ) : Prop :=
  ∃ p : ℕ, n = p + 3 ∧ 5 ≤ p ∧ p.Prime ∧ Latin26Prefix.residue p ≠ 5

theorem reduced_of_gap_three {m : ℕ} (he : Even (m + 1)) (hc : GapThree (m + 1)) :
    ReducedCountsDiffer m := by
  obtain ⟨p, hn, hp5, hp, hK⟩ := hc
  let : Fact p.Prime := ⟨hp⟩
  have h := alonTarsi_add_three_uncond p hp5 hn hK
  exact reduced_of_external m he ((alonTarsiEvenOdd_ne_zero_iff _).2 h.2.2.2.1)

/-- A gap-five residue gives a certificate for the same reduced-square target.
The modular equality is the input of Juenemann's signedLatinCount_add_five. -/
theorem reduced_of_gap_five {p m : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hn : m + 1 = p + 5) (he : Even (m + 1)) (r : ℤ)
    (hr : (fullLayerPoly 4 (m + 1)).eval 1 ≡ p * r [ZMOD (p : ℤ) ^ 2])
    (hu : (24 : ZMod p) * (r : ZMod p) ≠ 0) : ReducedCountsDiffer m := by
  obtain ⟨W, hW, hres⟩ := signedLatinCount_add_five hp hp5 hn hr
  apply reduced_of_external m he
  apply (alonTarsiEvenOdd_ne_zero_iff _).2
  rw [hW]
  apply mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  rintro rfl
  exact hu (by simpa using hres.symm)

/-- Unconditional finite prefix of the exact OMA reduced-square problem. -/
theorem reduced_below_94 (m : ℕ) (hlt : m + 1 < 94) (he : Even (m + 1))
    (hl : ¬ m.Prime) (hr : ¬ (m + 2).Prime) : ReducedCountsDiffer m :=
  reduced_of_gap_three he (Latin26Prefix.prime_residue (m + 1) (by omega) hlt he
    (by simpa using hl) hr)

/-- Unconditional coverage below 120 outside the two full-layer cases. -/
theorem reduced_except_94_118 (m : ℕ) (hlt : m + 1 < 120) (h94 : m + 1 ≠ 94)
    (h118 : m + 1 ≠ 118) (he : Even (m + 1)) (hl : ¬ m.Prime) (hr : ¬ (m + 2).Prime) :
    ReducedCountsDiffer m := by
  rcases Latin26Prefix.orders_below_120 (m + 1) (by omega) hlt he (by simpa using hl) hr with
    h | h | h
  · exact (h94 h).elim
  · exact (h118 h).elim
  · exact reduced_of_gap_three he h

/-- Only the two named full-layer congruences are needed to extend the prefix to 120. -/
theorem reduced_below_120 (h94 : FullLayerResidue94) (h118 : FullLayerResidue118)
    (m : ℕ) (hlt : m + 1 < 120) (he : Even (m + 1))
    (hl : ¬ m.Prime) (hr : ¬ (m + 2).Prime) : ReducedCountsDiffer m := by
  rcases Latin26Prefix.orders_below_120 (m + 1) (by omega) hlt he (by simpa using hl) hr with
    h | h | h
  · have : m = 93 := by omega
    subst m
    exact reduced_of_external 93 he (alonTarsiEvenOdd_94_ne_zero h94)
  · have : m = 117 := by omega
    subst m
    exact reduced_of_external 117 he (alonTarsiEvenOdd_118_ne_zero h118)
  · exact reduced_of_gap_three he h

/-- Equivalent residual of the original H3, with the certified orders removed. -/
theorem h3_iff_residual :
    OMA.R_opg_even_vs_odd_latin_squares_R1.H3 ↔
      ∀ m : ℕ, 94 ≤ m + 1 → ¬ GapThree (m + 1) → Even (m + 1) →
        ¬ m.Prime → ¬ (m + 2).Prime → ReducedCountsDiffer m := by
  constructor
  · intro h m _ _ he hl hr
    exact h m he hl hr
  · intro h m he hl hr
    by_cases hs : m + 1 < 94
    · exact reduced_below_94 m hs he hl hr
    by_cases hc : GapThree (m + 1)
    · exact reduced_of_gap_three he hc
    · exact h m (by omega) hc he hl hr

end LatinBridge

#print axioms LatinBridge.reduced_of_gap_three
#print axioms LatinBridge.reduced_of_gap_five
#print axioms LatinBridge.reduced_below_94
#print axioms LatinBridge.reduced_except_94_118
#print axioms LatinBridge.reduced_below_120
#print axioms LatinBridge.h3_iff_residual
