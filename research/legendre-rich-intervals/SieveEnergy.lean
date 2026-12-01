import Mathlib

/-! A finite second-moment inequality for an interval sieve. -/
namespace SieveEnergy
open Finset

theorem bound (D I P : Finset ℕ) (R H : ℕ) (sig : ℕ → ℕ → ℝ)
    (hd : ∀ d ∈ D, 1 ≤ d ∧ d ≤ R) (hP : P ⊆ I)
    (hon : ∀ n ∈ P, ∀ d ∈ D, sig d n = 1)
    (hpair : ∀ d ∈ D, ∀ e ∈ D,
      ∑ n ∈ I, sig d n * sig e n ≤
        (if d=e then (H:ℝ)*d.totient else 0) + 2*((R:ℝ)+1)^4) :
    (P.card:ℝ)*(∑ d ∈ D, (d:ℝ)⁻¹)^2 ≤
      (H:ℝ)*(∑ d ∈ D, (d:ℝ)⁻¹) + 2*((R:ℝ)+1)^6 := by
  classical
  let w := fun d : ℕ => (d:ℝ)⁻¹
  let f := fun n => ∑ d ∈ D, w d * sig d n
  let E := 2*((R:ℝ)+1)^4
  have hfirst : (P.card:ℝ)*(∑ d ∈ D, w d)^2 ≤ ∑ n ∈ I, f n ^ 2 := calc
    _ = ∑ n ∈ P, f n^2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro n hn
      have he : f n = ∑ d ∈ D, w d := by
        apply sum_congr rfl
        intro d hdd
        rw [hon n hn d hdd, mul_one]
      rw [he]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => sq_nonneg _)
  have hexpand : (∑ n ∈ I, f n^2) =
      ∑ d ∈ D, ∑ e ∈ D, w d*w e*(∑ n ∈ I, sig d n*sig e n) := by
    simp only [f,pow_two,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  have hw (d : ℕ) (h : d ∈ D) : 0 ≤ w d ∧ w d ≤ 1 := by
    have hh : 1 ≤ (d:ℝ) := by exact_mod_cast (hd d h).1
    exact ⟨by dsimp [w]; positivity, (inv_le_one_of_one_le₀ hh)⟩
  have hbound (d : ℕ) (hdd : d ∈ D) (e : ℕ) (hee : e ∈ D) :
      w d*w e*(∑ n ∈ I, sig d n*sig e n) ≤
      (if d=e then (H:ℝ)*w d else 0) + E := by
    have huv := mul_le_mul_of_nonneg_left (hpair d hdd e hee) (mul_nonneg (hw d hdd).1 (hw e hee).1)
    change _ ≤ w d*w e*((if d=e then (H:ℝ)*d.totient else 0)+E) at huv
    apply huv.trans
    rw [mul_add]
    apply add_le_add
    · split_ifs with h
      · subst e
        have hφ : (d.totient:ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
        have hp : 0 < (d:ℝ) := by exact_mod_cast (hd d hdd).1
        dsimp [w]
        calc
          _ ≤ (d:ℝ)⁻¹*(d:ℝ)⁻¹*((H:ℝ)*d) := by gcongr
          _ = _ := by field_simp
      · simp
    · have hw₁ : w d*w e ≤ 1 := mul_le_one₀ (hw d hdd).2 (hw e hee).1 (hw e hee).2
      exact (mul_le_mul_of_nonneg_right hw₁ (by dsimp [E]; positivity)).trans_eq (one_mul E)
  have hcard : D.card ≤ R+1 := by
    rw [← card_range (R+1)]
    exact card_le_card (fun d h => mem_range.mpr (by have := (hd d h).2; omega))
  have hreal : (D.card:ℝ) ≤ (R:ℝ)+1 := by exact_mod_cast hcard
  calc
    _ ≤ _ := hfirst
    _ = _ := hexpand
    _ ≤ ∑ d ∈ D, ∑ e ∈ D, ((if d=e then (H:ℝ)*w d else 0)+E) :=
      sum_le_sum (fun d h => sum_le_sum (hbound d h))
    _ = (H:ℝ)*(∑ d ∈ D, w d)+(D.card:ℝ)^2*E := by
      simp [sum_add_distrib, ← mul_sum, pow_two, mul_assoc]
    _ ≤ _ := by
      apply add_le_add (le_refl _)
      calc
        _ ≤ ((R:ℝ)+1)^2*E := by gcongr
        _ = _ := by dsimp [E]; ring

end SieveEnergy
#print axioms SieveEnergy.bound