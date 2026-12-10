import OMAReductions.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1
import Digits
import ReverseBands

/-! The two-cell digit condition is equivalent to the original variance step. -/

open Finset Filter
open scoped Topology Classical

namespace DigitPack

theorem variance_iff_digit_bands :
    OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1.H2 ↔
    OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1.H2 := by
  classical
  constructor
  · intro hv k hk
    let u (n : ℕ) : ℝ := (Erdos400.g k n : ℝ) / Real.log (n : ℝ)
    obtain ⟨M, hM, hu⟩ := OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1.g_ratio_bounded k hk
    have hb (n : ℕ) (hn : 2 ≤ n) : 0 ≤ u n ∧ u n ≤ M := by
      have hp : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      exact ⟨div_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp), (le_abs_self _).trans (hu n hn)⟩
    obtain ⟨K,hK⟩ := bands_of_variance u M hM hb (hv k hk)
    refine ⟨K, fun q hq => ?_⟩
    filter_upwards [hK q hq] with x hx
    obtain ⟨t,ht, hc⟩ := hx
    refine ⟨t, ht, ?_⟩
    let hit (n s : ℕ) := ∃ a : Fin k → ℕ, (∀ i, a i ≤ n) ∧
      (∀ p : ℕ, p.Prime → p ≤ n →
        (∑ i, (a i - (Nat.digits p (a i)).sum)) ≤ n - (Nat.digits p n).sum) ∧
      n ^ s ≤ 2 ^ (q * ((∑ i, a i) - n))
    have he : ((Icc 2 x).filter (fun n => ¬ (hit n t ∧ ¬ hit n (t+2)))) =
        ((Icc 2 x).filter (fun n => ¬ ((t : ℝ) / ((q : ℝ) * Real.log 2) ≤ u n ∧
          u n < (t : ℝ) / ((q : ℝ) * Real.log 2) + (2 / Real.log 2) / (q : ℝ)))) := by
      apply Finset.filter_congr
      intro n hn
      have hn2 := (Finset.mem_Icc.mp hn).1
      have h (s : ℕ) : hit n s ↔ n^s ≤ 2^(q*Erdos400.g k n) := (hit_iff k n q s hn2).symm
      rw [h t,h (t+2)]
      exact not_congr (OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1.band_iff (Erdos400.g k n) n q t hn2 hq)
    change q * ((Icc 2 x).filter (fun n => ¬ (hit n t ∧ ¬ hit n (t+2)))).card ≤ x
    rw [he]
    exact_mod_cast hc
  · exact OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1.main hit_iff

end DigitPack

#print axioms DigitPack.variance_iff_digit_bands

