import Mathlib

open Finset
open scoped BigOperators

namespace SieveHarmonic

def support (R : ℕ) : Finset ℕ := (Finset.Icc 1 R).filter Squarefree

noncomputable def mass (R : ℕ) : ℝ :=
  ∑ d ∈ support R, (d : ℝ)⁻¹

private theorem exists_squarefree_mul_sq {n : ℕ} (hn : 0 < n) :
    ∃ d b : ℕ, Squarefree d ∧ 0 < b ∧ n = d * b ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hsf, by decide, by simp⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨p, hp, k, hk⟩ := hsf
      have hkpos : 0 < k := by
        by_contra! h
        have : k = 0 := by omega
        simp [this] at hk
        omega
      have hpk : 1 < p * p := by nlinarith [hp.two_le]
      have hkn : k < n := by
        rw [hk]
        simpa using Nat.mul_lt_mul_of_pos_right hpk hkpos
      obtain ⟨d, b, hd, hb, heq⟩ := ih k hkn hkpos
      exact ⟨d, p * b, hd, Nat.mul_pos hp.pos hb, by rw [hk, heq]; ring⟩

private theorem sum_inv_sq_le_two (R : ℕ) :
    (∑ b ∈ Finset.Icc 1 R, ((b : ℝ) ^ 2)⁻¹) ≤ 2 := by
  have h := hasSum_zeta_two
  simp only [one_div] at h
  calc
    _ ≤ ∑' b : ℕ, ((b : ℝ) ^ 2)⁻¹ :=
      h.summable.sum_le_tsum _ (fun b _ => by positivity)
    _ = Real.pi ^ 2 / 6 := h.tsum_eq
    _ ≤ 2 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]

theorem log_le_mass (R : ℕ) (_hR : 2 ≤ R) :
    (1 / 2 : ℝ) * Real.log (R : ℝ) ≤ mass R := by
  classical
  let s := Finset.Icc 1 R
  let f : ℕ × ℕ → ℕ := fun db => db.1 * db.2 ^ 2
  have himage : s ⊆ (support R ×ˢ s).image f := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := Finset.mem_Icc.mp hn
    obtain ⟨d, b, hd, hb, heq⟩ := exists_squarefree_mul_sq (by omega : 0 < n)
    have hdn : d ≤ n := Nat.le_of_dvd (by omega) ⟨b ^ 2, heq⟩
    have hbn : b ≤ n := Nat.le_of_dvd (by omega) ⟨d * b, by rw [heq]; ring⟩
    refine Finset.mem_image.mpr ⟨(d, b), Finset.mem_product.mpr ⟨?_, ?_⟩, heq.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hd.ne_zero, hdn.trans hn₂⟩, hd⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, hbn.trans hn₂⟩
  have hmass : 0 ≤ mass R := Finset.sum_nonneg (fun _ _ => by positivity)
  have hlog : Real.log (R : ℝ) ≤ ∑ n ∈ s, (n : ℝ)⁻¹ := by
    simpa [s, harmonic_eq_sum_Icc] using log_le_harmonic_floor (R : ℝ) (by positivity)
  have hsum : (∑ n ∈ s, (n : ℝ)⁻¹) ≤ 2 * mass R := calc
    _ ≤ ∑ n ∈ (support R ×ˢ s).image f, (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg himage (fun _ _ _ => by positivity)
    _ ≤ ∑ db ∈ support R ×ˢ s, ((f db : ℕ) : ℝ)⁻¹ :=
      Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
    _ = mass R * (∑ b ∈ s, ((b : ℝ) ^ 2)⁻¹) := by
      rw [Finset.sum_product, mass, Finset.sum_mul]
      simp_rw [f, Nat.cast_mul, Nat.cast_pow, mul_inv, Finset.mul_sum]
    _ ≤ 2 * mass R := by
      rw [mul_comm 2]
      exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_two R) hmass
  linarith

end SieveHarmonic

#print axioms SieveHarmonic.log_le_mass
