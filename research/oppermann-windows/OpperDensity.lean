import LegendreRich
import OpperFrequent

open Finset Filter
open scoped ArithmeticFunction Topology Classical
namespace Oppermann

/-- If each selected k can be charged to k or k+1, one center accounts for at most
two selected indices. The final center X is included. -/
theorem card_le_twice_of_neighbor {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (transfer : ∀ k, 2 ≤ k → P k → Q k ∨ Q (k+1)) (X : ℕ) :
    ((Ico 2 X).filter P).card ≤ 2 * ((Icc 2 X).filter Q).card := by
  let s := (Ico 2 X).filter P
  let t := (Icc 2 X).filter Q
  let f := fun k : ℕ => if Q k then (k, false) else (k+1, true)
  have hm (k : ℕ) (hk : k ∈ s) : f k ∈ t ×ˢ (univ : Finset Bool) := by
    obtain ⟨hkI, hP⟩ := mem_filter.mp hk
    obtain ⟨hk2, hkX⟩ := mem_Ico.mp hkI
    by_cases hq : Q k
    · simpa only [f, if_pos hq, mem_product, mem_univ, and_true] using
        (show k ∈ t from mem_filter.mpr ⟨mem_Icc.mpr ⟨hk2, hkX.le⟩, hq⟩)
    · simpa only [f, if_neg hq, mem_product, mem_univ, and_true] using
        (show k+1 ∈ t from mem_filter.mpr
          ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (transfer k hk2 hP).resolve_left hq⟩)
  have hinj (i j : ℕ) (h : f i = f j) : i = j := by
    by_cases hi : Q i <;> by_cases hj : Q j <;> simp_all [f]
  have hb := card_le_card_of_injOn f hm (fun i _ j _ h => hinj i j h)
  simpa only [card_product, card_univ, Fintype.card_bool, Nat.mul_comm] using hb

/-- At least a fixed positive proportion of centers up to X have linear total
von Mangoldt mass. Both endpoints of each half-window are omitted. -/
theorem lower_density_linear_total_mass :
    ∀ᶠ X : ℕ in atTop, (Real.log 2 / 46080) * (X : ℝ) ≤
      (((Icc 2 X).filter fun x : ℕ => (Real.log 2 / 192) * (x : ℝ) ≤
        (∑ p ∈ Ioo (x*(x-1)) (x^2), Λ p) +
          (∑ p ∈ Ioo (x^2) (x*(x+1)), Λ p)).card : ℝ) := by
  let P := fun k : ℕ => (Real.log 2 / 48) * (k : ℝ) / Real.log k ≤ (LegendreMass.occ k : ℝ)
  let Q := fun x : ℕ => (Real.log 2 / 192) * (x : ℝ) ≤
    (∑ p ∈ Ioo (x*(x-1)) (x^2), Λ p) + (∑ p ∈ Ioo (x^2) (x*(x+1)), Λ p)
  have transfer (k : ℕ) (hk : 2 ≤ k) (h : P k) : Q k ∨ Q (k+1) := by
    have ht := linear_total_mass_or_succ hk (d := Real.log 2 / 48) (by positivity) h
    simpa only [Q, show Real.log 2 / 48 / 4 = Real.log 2 / 192 by ring] using ht
  filter_upwards [LegendreRich.lower_density_explicit] with X hX
  change Real.log 2 / 23040 * (X : ℝ) ≤ (((Ico 2 X).filter P).card : ℝ) at hX
  change Real.log 2 / 46080 * (X : ℝ) ≤ (((Icc 2 X).filter Q).card : ℝ)
  have hc := card_le_twice_of_neighbor (P := P) (Q := Q) transfer X
  have hc' : (((Ico 2 X).filter P).card : ℝ) ≤ 2*(((Icc 2 X).filter Q).card : ℝ) := by
    exact_mod_cast hc
  linarith

end Oppermann

#print axioms Oppermann.lower_density_linear_total_mass
#print axioms Oppermann.card_le_twice_of_neighbor