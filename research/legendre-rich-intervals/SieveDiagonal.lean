import Mathlib

/-!
# Möbius diagonalization of the gcd sum

The divisor sum of Euler's totient expands gcd into a sum over common
divisors. On a squarefree divisor interval the Möbius sum is supported
only at its upper endpoint.
-/

namespace SieveDiagonal

open Finset
open ArithmeticFunction

local notation "μ" => ArithmeticFunction.moebius

private def maskedMu (k i : ℕ) : ℝ := if k ∣ i then (μ i : ℝ) else 0

private theorem sum_moebius (n : ℕ) :
    (∑ i ∈ n.divisors, (μ i : ℝ)) = if n = 1 then 1 else 0 := by
  have h : (∑ i ∈ n.divisors, μ i) = if n = 1 then (1 : ℤ) else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  exact_mod_cast h

private theorem sum_maskedMu {n : ℕ} (hn : Squarefree n) (k : ℕ) :
    (∑ i ∈ n.divisors, maskedMu k i) = if k = n then (μ n : ℝ) else 0 := by
  unfold maskedMu
  by_cases hk : k ∣ n
  · have hkn : k * (n / k) = n := Nat.mul_div_cancel' hk
    have hkpos : 0 < k := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn.ne_zero hk)
    have hq : n / k ≠ 0 := by
      intro h
      exact hn.ne_zero (by simpa [h] using hkn.symm)
    have heq : n / k = 1 ↔ k = n := by
      constructor
      · intro h
        simpa [h] using hkn
      · intro h
        subst k
        exact Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero)
    rw [← Finset.sum_filter]
    calc
      (∑ i ∈ n.divisors.filter (fun i => k ∣ i), (μ i : ℝ)) =
          ∑ t ∈ (n / k).divisors, (μ (k * t) : ℝ) := by
        symm
        refine Finset.sum_bij (fun t _ => k * t) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro t ht
          refine Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨?_, hn.ne_zero⟩, dvd_mul_right _ _⟩
          rw [← hkn]
          exact Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors ht)
        · intro t _ u _ h
          exact Nat.eq_of_mul_eq_mul_left hkpos h
        · intro i hi
          rcases Finset.mem_filter.1 hi with ⟨hi, ⟨t, rfl⟩⟩
          refine ⟨t, Nat.mem_divisors.2 ⟨?_, hq⟩, rfl⟩
          apply Nat.dvd_of_mul_dvd_mul_left hkpos
          rw [hkn]
          exact Nat.dvd_of_mem_divisors hi
      _ = (μ k : ℝ) * ∑ t ∈ (n / k).divisors, (μ t : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hkt : k * t ∣ n := hkn ▸ Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors ht)
        rw [isMultiplicative_moebius.map_mul_of_coprime
          (Nat.coprime_of_squarefree_mul (hn.squarefree_of_dvd hkt)), Int.cast_mul]
      _ = if k = n then (μ n : ℝ) else 0 := by
        simp only [sum_moebius, heq]
        split_ifs with h
        · simp [h]
        · simp
  · have hne : k ≠ n := by
      rintro rfl
      exact hk dvd_rfl
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun i hi => if_neg ?_
    exact fun h => hk (h.trans (Nat.dvd_of_mem_divisors hi))

private theorem gcd_eq_sum_totient {n i j : ℕ} (hi : i ∈ n.divisors) :
    (i.gcd j : ℝ) =
      ∑ k ∈ n.divisors, if k ∣ i.gcd j then (k.totient : ℝ) else 0 := by
  rw [← Finset.sum_filter,
    Nat.divisors_filter_dvd_of_dvd (Nat.mem_divisors.1 hi).2
      ((Nat.gcd_dvd_left i j).trans (Nat.dvd_of_mem_divisors hi))]
  exact_mod_cast (Nat.sum_totient (i.gcd j)).symm

/-- The Möbius-weighted gcd pairing is diagonal on squarefree integers. -/
theorem diagonal {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    (∑ i ∈ d.divisors, ∑ j ∈ e.divisors,
      (μ i : ℝ) * (μ j : ℝ) * (i.gcd j : ℝ)) =
      if d = e then (d.totient : ℝ) else 0 := by
  calc
    (∑ i ∈ d.divisors, ∑ j ∈ e.divisors,
      (μ i : ℝ) * (μ j : ℝ) * (i.gcd j : ℝ)) =
        ∑ i ∈ d.divisors, ∑ j ∈ e.divisors, ∑ k ∈ d.divisors,
          (k.totient : ℝ) * maskedMu k i * maskedMu k j := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
      rw [gcd_eq_sum_totient (j := j) hi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [maskedMu, Nat.dvd_gcd_iff]
      by_cases hki : k ∣ i <;> by_cases hkj : k ∣ j <;> simp [hki, hkj, mul_comm, mul_left_comm, mul_assoc]
    _ = ∑ k ∈ d.divisors, (k.totient : ℝ) *
          (∑ i ∈ d.divisors, maskedMu k i) * (∑ j ∈ e.divisors, maskedMu k j) := by
      calc
        _ = ∑ i ∈ d.divisors, ∑ k ∈ d.divisors, ∑ j ∈ e.divisors,
            (k.totient : ℝ) * maskedMu k i * maskedMu k j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
          rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = if d = e then (d.totient : ℝ) else 0 := by
      simp_rw [sum_maskedMu hd, sum_maskedMu he]
      rw [Finset.sum_eq_single d]
      · rw [if_pos rfl]
        by_cases h : d = e
        · subst e
          rw [if_pos rfl, if_pos rfl, mul_assoc, ← pow_two]
          have hs : (μ d : ℝ) ^ 2 = 1 := by
            exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hd
          rw [hs, mul_one]
        · simp [h]
      · intro k _ hk
        simp [hk]
      · intro h
        exact (h (Nat.mem_divisors.2 ⟨dvd_refl d, hd.ne_zero⟩)).elim

end SieveDiagonal

#print axioms SieveDiagonal.diagonal
