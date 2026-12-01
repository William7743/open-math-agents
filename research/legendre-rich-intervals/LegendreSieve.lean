import SieveInterval
import SieveDiagonal
import SieveEnergy
import SieveScale
import SieveHarmonic
import SieveWindows

/-! An elementary uniform upper bound for primes in translated intervals. -/
namespace LegendreSieve
open Finset Filter SieveHarmonic SieveInterval SieveWindows

theorem long_starts_explicit (H x : ℕ) (hH : 2^24 ≤ H) (hx : H ≤ x) :
    (count x H:ℝ) ≤ 96*H/Real.log H := by
  obtain ⟨R,hR,hRH,scale⟩ := SieveScale.explicit_level (by norm_num : (0:ℝ)<1/2) H hH
  norm_num at scale
  let I := Ioc x (x+H)
  let P := I.filter Nat.Prime
  let D := support R
  have hd (d : ℕ) (hh : d ∈ D) : 1 ≤ d ∧ d ≤ R := mem_Icc.mp (mem_filter.mp hh).1
  have hs (d : ℕ) (hh : d ∈ D) : Squarefree d := (mem_filter.mp hh).2
  have h1 : 1 ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,by omega⟩,squarefree_one⟩
  have hm : (1:ℝ) ≤ mass R := by
    simpa [mass, D] using (single_le_sum (f := fun d : ℕ => (d:ℝ)⁻¹)
      (fun _ _ => by positivity) h1)
  apply scale (mass R) (P.card:ℝ) hm (log_le_mass R hR) (by positivity)
  apply SieveEnergy.bound D I P R H signal hd (filter_subset ..)
  · intro n hn d hdd
    obtain ⟨hI,hprime⟩ := mem_filter.mp hn
    exact signal_prime d n hprime ((hd d hdd).2.trans_lt
      ((hRH.trans hx).trans_lt (mem_Ioc.mp hI).1)) (hd d hdd).1
  · intro d hdd e hee
    have h := (abs_le.mp (correlation_bound d e x H (hd d hdd).1 (hd e hee).1)).2
    rw [SieveDiagonal.diagonal (hs d hdd) (hs e hee),mul_ite,mul_zero] at h
    have hd' : (d:ℝ) ≤ (R:ℝ)+1 := by exact_mod_cast (Nat.le_succ_of_le (hd d hdd).2)
    have he' : (e:ℝ) ≤ (R:ℝ)+1 := by exact_mod_cast (Nat.le_succ_of_le (hd e hee).2)
    have hh : (d:ℝ)^2*(e:ℝ)^2 ≤ ((R:ℝ)+1)^4 := calc
      _ ≤ ((R:ℝ)+1)^2*((R:ℝ)+1)^2 := by gcongr
      _ = _ := by ring
    change _ ≤ (if d=e then (H:ℝ)*d.totient else 0)+2*((R:ℝ)+1)^4
    dsimp only [I]
    linarith [sq_nonneg (((R:ℝ)+1)^2)]

theorem eventual_explicit : ∀ᶠ H : ℕ in atTop, ∀ x : ℕ, H ≤ x →
    (count x H:ℝ) ≤ 96*H/Real.log H := by
  filter_upwards [eventually_ge_atTop (2^24)] with H hH x hx
  exact long_starts_explicit H x hH hx

theorem long_starts : LongStarts := ⟨96,by norm_num,eventual_explicit⟩

theorem square_upper_explicit : ∀ᶠ k : ℕ in atTop,
    (LegendreMass.occ k:ℝ) ≤ 288*k/Real.log k := by
  convert square_from_bound (by norm_num : (0:ℝ)<96) eventual_explicit using 1; norm_num

theorem all_starts : AllStarts := all_of_long long_starts

theorem square_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, (LegendreMass.occ k:ℝ) ≤ C*k/Real.log k :=
  square_of_long long_starts

end LegendreSieve
#print axioms LegendreSieve.long_starts_explicit
#print axioms LegendreSieve.all_starts
#print axioms LegendreSieve.square_upper