import Mathlib

open Finset
open scoped BigOperators

namespace SieveInterval

/-- The divisor-weighted Möbius sum evaluated at `n`. -/
def signal (d n : ℕ) : ℝ :=
  ∑ i ∈ d.divisors, if i ∣ n then (ArithmeticFunction.moebius i : ℝ) * (i : ℝ) else 0

private def pairWeight (i j : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius i : ℝ) * (i : ℝ)) *
    ((ArithmeticFunction.moebius j : ℝ) * (j : ℝ))

private def multipleCount (x H k : ℕ) : ℕ :=
  ((Ioc x (x + H)).filter (fun n ↦ k ∣ n)).card

private theorem multipleCount_eq (x H k : ℕ) :
    multipleCount x H k = (x + H) / k - x / k := by
  have hsubset : (Ioc 0 x).filter (fun n ↦ k ∣ n) ⊆
      (Ioc 0 (x + H)).filter (fun n ↦ k ∣ n) := by
    intro n hn
    simp only [mem_filter, mem_Ioc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.le_add_right x H)⟩, hn.2⟩
  have hinterval : (Ioc x (x + H)).filter (fun n ↦ k ∣ n) =
      (Ioc 0 (x + H)).filter (fun n ↦ k ∣ n) \
        (Ioc 0 x).filter (fun n ↦ k ∣ n) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_sdiff]
    omega
  rw [multipleCount, hinterval, card_sdiff_of_subset hsubset,
    Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]

private theorem multipleCount_error (x H k : ℕ) :
    |(multipleCount x H k : ℝ) - (H : ℝ) / (k : ℝ)| ≤ 1 := by
  have hmono : x / k ≤ (x + H) / k := Nat.div_le_div_right (Nat.le_add_right x H)
  rw [multipleCount_eq, Nat.cast_sub hmono, ← Nat.floor_div_eq_div (K := ℝ),
    ← Nat.floor_div_eq_div (K := ℝ)]
  have ha := Nat.floor_le (a := ((x + H : ℕ) : ℝ) / (k : ℝ)) (by positivity)
  have hb := Nat.floor_le (a := (x : ℝ) / (k : ℝ)) (by positivity)
  have hc := Nat.lt_floor_add_one (((x + H : ℕ) : ℝ) / (k : ℝ))
  have hd := Nat.lt_floor_add_one ((x : ℝ) / (k : ℝ))
  rw [Nat.cast_add, add_div] at ha hc ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem signal_product_sum (d e x H : ℕ) :
    (∑ n ∈ Ioc x (x + H), signal d n * signal e n) =
      ∑ i ∈ d.divisors, ∑ j ∈ e.divisors,
        pairWeight i j * (multipleCount x H (Nat.lcm i j) : ℝ) := by
  calc
    _ = ∑ n ∈ Ioc x (x + H), ∑ i ∈ d.divisors, ∑ j ∈ e.divisors,
          if Nat.lcm i j ∣ n then pairWeight i j else 0 := by
      refine sum_congr rfl fun n _ ↦ ?_
      unfold signal
      rw [sum_mul]
      simp only [mul_sum]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
      by_cases hi : i ∣ n <;> by_cases hj : j ∣ n <;> simp [pairWeight, Nat.lcm_dvd_iff, hi, hj]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← sum_filter]
      simp [multipleCount, mul_comm]

private theorem mainTerm_eq (i j H : ℕ) (hi : 0 < i) (hj : 0 < j) :
    pairWeight i j * ((H : ℝ) / (Nat.lcm i j : ℝ)) =
      (H : ℝ) * ((ArithmeticFunction.moebius i : ℝ) *
        (ArithmeticFunction.moebius j : ℝ) * (Nat.gcd i j : ℝ)) := by
  have hlcm : (Nat.lcm i j : ℝ) ≠ 0 := by
    exact_mod_cast Nat.lcm_ne_zero hi.ne' hj.ne'
  have hproduct : (Nat.gcd i j : ℝ) * (Nat.lcm i j : ℝ) = (i : ℝ) * (j : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm i j
  have hquot : (i : ℝ) * (j : ℝ) / (Nat.lcm i j : ℝ) = (Nat.gcd i j : ℝ) := by
    exact (div_eq_iff hlcm).mpr hproduct.symm
  calc
    _ = (H : ℝ) * ((ArithmeticFunction.moebius i : ℝ) *
          (ArithmeticFunction.moebius j : ℝ) * ((i : ℝ) * (j : ℝ) / (Nat.lcm i j : ℝ))) := by
      unfold pairWeight
      ring
    _ = _ := by rw [hquot]

private theorem pairWeight_abs_le (d e i j : ℕ) (hd : 0 < d) (he : 0 < e)
    (hi : i ∈ d.divisors) (hj : j ∈ e.divisors) :
    |pairWeight i j| ≤ (d : ℝ) * (e : ℝ) := by
  have hm (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hid : (i : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hi)
  have hje : (j : ℝ) ≤ (e : ℝ) := by exact_mod_cast Nat.le_of_dvd he (Nat.dvd_of_mem_divisors hj)
  have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  simp only [pairWeight, abs_mul, abs_of_nonneg hi_nonneg, abs_of_nonneg hj_nonneg]
  calc
    _ ≤ (1 * (d : ℝ)) * (1 * (e : ℝ)) := by gcongr <;> apply hm
    _ = _ := by simp

/-- The main term of the correlation over a natural interval, with a uniform error bound. -/
theorem correlation_bound (d e x H : ℕ) (hd : 0 < d) (he : 0 < e) :
    |(∑ n ∈ Ioc x (x + H), signal d n * signal e n) -
      (H : ℝ) * (∑ i ∈ d.divisors, ∑ j ∈ e.divisors,
        (ArithmeticFunction.moebius i : ℝ) * (ArithmeticFunction.moebius j : ℝ) *
          (Nat.gcd i j : ℝ))| ≤ (d : ℝ)^2 * (e : ℝ)^2 := by
  have hmain : (H : ℝ) * (∑ i ∈ d.divisors, ∑ j ∈ e.divisors,
        (ArithmeticFunction.moebius i : ℝ) * (ArithmeticFunction.moebius j : ℝ) *
          (Nat.gcd i j : ℝ)) = ∑ i ∈ d.divisors, ∑ j ∈ e.divisors,
        pairWeight i j * ((H : ℝ) / (Nat.lcm i j : ℝ)) := by
    simp only [mul_sum]
    exact sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦
      (mainTerm_eq i j H (Nat.pos_of_mem_divisors hi) (Nat.pos_of_mem_divisors hj)).symm
  rw [signal_product_sum, hmain, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ i ∈ d.divisors, |∑ j ∈ e.divisors, pairWeight i j *
          ((multipleCount x H (Nat.lcm i j) : ℝ) - (H : ℝ) / (Nat.lcm i j : ℝ))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ d.divisors, ∑ j ∈ e.divisors, (d : ℝ) * (e : ℝ) := by
      refine sum_le_sum fun i hi ↦ (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
      rw [abs_mul]
      calc
        _ ≤ ((d : ℝ) * (e : ℝ)) * 1 :=
          mul_le_mul (pairWeight_abs_le d e i j hd he hi hj)
            (multipleCount_error x H (Nat.lcm i j)) (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    _ = (d.divisors.card : ℝ) * (e.divisors.card : ℝ) * ((d : ℝ) * (e : ℝ)) := by
      simp only [sum_const, nsmul_eq_mul]
      ring
    _ ≤ ((d : ℝ) * (e : ℝ)) * ((d : ℝ) * (e : ℝ)) := by
      have hcd : (d.divisors.card : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast Nat.card_divisors_le_self d
      have hce : (e.divisors.card : ℝ) ≤ (e : ℝ) := by
        exact_mod_cast Nat.card_divisors_le_self e
      gcongr
    _ = _ := by ring

/-- At a prime larger than the cutoff, only the divisor `1` contributes. -/
theorem signal_prime (d n : ℕ) (hn : n.Prime) (hdn : d < n) (hd : 0 < d) :
    signal d n = 1 := by
  unfold signal
  rw [sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd d, hd.ne'⟩)]
  · simp
  · intro i hi hine
    have hnot : ¬ i ∣ n := by
      intro hin
      rcases (Nat.dvd_prime hn).mp hin with hi1 | hin'
      · exact hine hi1
      · exact (not_le_of_gt hdn) (hin' ▸ Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hi))
    rw [if_neg hnot]

end SieveInterval

#print axioms SieveInterval.correlation_bound
#print axioms SieveInterval.signal_prime
