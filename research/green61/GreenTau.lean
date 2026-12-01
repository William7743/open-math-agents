import Mathlib

/-! A subpolynomial bound for the divisor-counting function. -/

namespace GreenTau

private theorem prime_power_bound (b C : ℝ) (hb : 1 ≤ b) (hC : 1 ≤ C)
    (hCb : 1 ≤ C * (b - 1)) (e : ℕ) : (e : ℝ) + 1 ≤ C * b ^ e := by
  have hBern : 1 + (e : ℝ) * (b - 1) ≤ b ^ e := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ b - 1) e
    rwa [show 1 + (b - 1) = b by ring] at h
  calc
    (e : ℝ) + 1 ≤ C + (e : ℝ) * (C * (b - 1)) := by
      have h := mul_le_mul_of_nonneg_left hCb (Nat.cast_nonneg e)
      linarith
    _ = C * (1 + (e : ℝ) * (b - 1)) := by ring
    _ ≤ C * b ^ e := mul_le_mul_of_nonneg_left hBern (by linarith)

/-- For every positive exponent, the number of divisors is bounded by a constant
times that power of the integer. -/
theorem exists_divisors_card_le_rpow (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let b : ℝ := (2 : ℝ) ^ δ
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hδ
  let D : ℝ := max 1 (1 / (b - 1))
  have hD : 1 ≤ D := le_max_left _ _
  have hDb : 1 ≤ D * (b - 1) :=
    (div_le_iff₀ (sub_pos.mpr hb)).mp (le_max_right _ _)
  obtain ⟨Q, hQ⟩ := exists_nat_gt ((2 : ℝ) ^ δ⁻¹)
  refine ⟨D ^ Q, one_le_pow₀ hD, ?_⟩
  intro n hn
  let coeff (p : ℕ) : ℝ := if p ∈ Finset.range Q then D else 1
  have hsmall (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤ coeff p * ((p : ℝ) ^ δ) ^ n.factorization p := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hbp : b ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by norm_num) hp2 hδ.le
    by_cases hpQ : p ∈ Finset.range Q
    · simp only [coeff, if_pos hpQ]
      refine prime_power_bound _ _ (hb.le.trans hbp) hD (hDb.trans ?_) _
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hbp 1) (by linarith)
    · simp only [coeff, if_neg hpQ]
      have hpQ' : (Q : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast Nat.le_of_not_gt (fun h => hpQ (Finset.mem_range.mpr h))
      have hpδ : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ δ⁻¹) ^ δ := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              inv_mul_cancel₀ hδ.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ δ :=
            Real.rpow_le_rpow (by positivity) (hQ.le.trans hpQ') hδ.le
      exact prime_power_bound _ _ (by linarith) le_rfl (by linarith) _
  have hcoeff_product : (∏ p ∈ n.primeFactors, coeff p) ≤ D ^ Q := by
    rw [show (∏ p ∈ n.primeFactors, coeff p) =
      ∏ p ∈ n.primeFactors.filter (· ∈ Finset.range Q), D by
        simp [coeff, Finset.prod_ite]]
    calc
      (∏ _ ∈ n.primeFactors.filter (· ∈ Finset.range Q), D) ≤
          ∏ _ ∈ Finset.range Q, D :=
        Finset.prod_le_prod_of_subset_of_one_le (fun _ hp => (Finset.mem_filter.mp hp).2)
          (fun _ _ => zero_le_one.trans hD) (fun _ _ _ => hD)
      _ = D ^ Q := by simp
  have hpow_product : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ n.factorization p) =
      (n : ℝ) ^ δ := by
    have hnprod : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
      have h := Nat.prod_factorization_pow_eq_self hn.ne'
      simp only [Finsupp.prod, Nat.support_factorization] at h
      exact_mod_cast h
    rw [← hnprod, ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity) δ]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
      ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm]
  rw [Nat.card_divisors hn.ne', Nat.cast_prod]
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)) ≤
        ∏ p ∈ n.primeFactors, (coeff p * ((p : ℝ) ^ δ) ^ n.factorization p) :=
      Finset.prod_le_prod (fun _ _ => by positivity) hsmall
    _ = (∏ p ∈ n.primeFactors, coeff p) * (n : ℝ) ^ δ := by
      rw [Finset.prod_mul_distrib, hpow_product]
    _ ≤ D ^ Q * (n : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_right hcoeff_product (by positivity)

end GreenTau

#print axioms GreenTau.exists_divisors_card_le_rpow
