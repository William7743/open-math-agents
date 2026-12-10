import OMAStatements.S_oeis_a000330
import Mathlib.NumberTheory.FLT.Three

/-!
# Affine indices in sums of three square pyramidal numbers

The third finite difference and Fermat's last theorem for exponent three force one
of the index slopes to vanish. The other two slopes cancel, and the remaining finite
differences force any affine sum to be constant.
-/

namespace PyramidalAffine

open OMA.S_oeis_a000330

private abbrev P := generalizedPolygonalPyramidal 4

private abbrev cubic (n : ℤ) : ℤ := n * (n + 1) * (2 * n + 1)

-- The divisibility argument comes from the local PyramidalPair development.
private theorem six_mul (n : ℤ) : 6 * P n = cubic n := by
  have hd : (6 : ℤ) ∣ cubic n := by
    unfold cubic
    rw [Int.dvd_iff_emod_eq_zero]
    rw [Int.mul_emod (n * (n + 1)), Int.mul_emod n, Int.add_emod n 1,
      Int.add_emod (2 * n) 1, Int.mul_emod 2 n]
    have h0 : 0 ≤ n % 6 := Int.emod_nonneg _ (by decide)
    have h6 : n % 6 < 6 := Int.emod_lt_of_pos _ (by decide)
    interval_cases n % 6 <;> norm_num
  change 6 * (n * (n + 1) * ((4 - 2) * n - (4 - 5)) / 6) = cubic n
  have heq : (4 - 2 : ℤ) * n - (4 - 5) = 2 * n + 1 := by ring
  rw [heq, mul_comm, Int.ediv_mul_cancel hd]

private theorem scaled_eval {u v w a b c m h t : ℤ}
    (ht : P (u * t + a) + P (v * t + b) + P (w * t + c) = m * t + h) :
    cubic (u * t + a) + cubic (v * t + b) + cubic (w * t + c) = 6 * (m * t + h) := by
  rw [← six_mul, ← six_mul, ← six_mul, ← mul_add, ← mul_add, ht]

private theorem zero_slope_of_cubic {u v w : ℤ} (h : u ^ 3 + v ^ 3 + w ^ 3 = 0) :
    u = 0 ∨ v = 0 ∨ w = 0 := by
  by_contra! hn
  have hflt := (fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree)
    u v (-w) hn.1 hn.2.1 (neg_ne_zero.mpr hn.2.2)
  exact hflt (by linear_combination h)

private theorem constant_of_zero_slope {u v a b c m h : ℤ}
    (hc : u ^ 3 + v ^ 3 = 0)
    (H : ∀ t : ℤ, -1 ≤ t → t ≤ 2 →
      P (u * t + a) + P (v * t + b) + P (0 * t + c) = m * t + h) :
    m = 0 := by
  have hv : v = -u :=
    (Odd.pow_injective (R := ℤ) (show Odd 3 by decide)) (by linear_combination hc)
  subst v
  have h0 := scaled_eval (H 0 (by decide) (by decide))
  have h1 := scaled_eval (H 1 (by decide) (by decide))
  have hn := scaled_eval (H (-1) (by decide) (by decide))
  unfold cubic at h0 h1 hn
  have hq : 12 * (u ^ 2 * (a + b + 1)) = 0 := by
    linear_combination h1 + hn - 2 * h0
  have hl : 12 * (u * (a - b) * (a + b + 1) - m) = 0 := by
    linear_combination h1 - hn
  have hprod := (mul_eq_zero.mp hq).resolve_left (by decide)
  rcases mul_eq_zero.mp hprod with hu | hab
  · have hu0 : u = 0 := eq_zero_of_pow_eq_zero hu
    simpa [hu0] using hl
  · simpa [hab] using hl

private theorem affine_rigid_on_window {u v w a b c m h : ℤ}
    (H : ∀ t : ℤ, -1 ≤ t → t ≤ 2 →
      P (u * t + a) + P (v * t + b) + P (w * t + c) = m * t + h) :
    m = 0 := by
  have h0 := scaled_eval (H 0 (by decide) (by decide))
  have h1 := scaled_eval (H 1 (by decide) (by decide))
  have hn := scaled_eval (H (-1) (by decide) (by decide))
  have h2 := scaled_eval (H 2 (by decide) (by decide))
  unfold cubic at h0 h1 hn h2
  have hc : 12 * (u ^ 3 + v ^ 3 + w ^ 3) = 0 := by
    linear_combination h2 - 3 * h1 + 3 * h0 - hn
  have hcube := (mul_eq_zero.mp hc).resolve_left (by decide)
  rcases zero_slope_of_cubic hcube with rfl | rfl | rfl
  · exact constant_of_zero_slope (u := v) (v := w) (a := b) (b := c) (c := a)
      (by simpa using hcube) (fun t ht₁ ht₂ => by
        simpa only [add_assoc, add_comm, add_left_comm] using H t ht₁ ht₂)
  · exact constant_of_zero_slope (u := u) (v := w) (a := a) (b := c) (c := b)
      (by simpa using hcube) (fun t ht₁ ht₂ => by
        simpa only [add_assoc, add_comm, add_left_comm] using H t ht₁ ht₂)
  · exact constant_of_zero_slope (by simpa using hcube) H

/-- An affine sum of three square pyramidal numbers at affine integer indices is constant. -/
theorem affine_rigid {u v w a b c m h : ℤ}
    (H : ∀ t : ℤ, P (u * t + a) + P (v * t + b) + P (w * t + c) = m * t + h) :
    m = 0 :=
  affine_rigid_on_window (fun t _ _ => H t)

/-- Agreement for integer parameters above any threshold also forces zero slope. -/
theorem affine_rigid_eventually {u v w a b c m h B : ℤ}
    (H : ∀ t : ℤ, B < t → P (u * t + a) + P (v * t + b) + P (w * t + c) = m * t + h) :
    m = 0 := by
  apply affine_rigid_on_window (u := u) (v := v) (w := w)
    (a := u * (B + 2) + a) (b := v * (B + 2) + b) (c := w * (B + 2) + c)
    (h := m * (B + 2) + h)
  intro t ht _
  simpa only [mul_add, add_assoc] using H (t + (B + 2)) (by omega)

end PyramidalAffine

#print axioms PyramidalAffine.affine_rigid
#print axioms PyramidalAffine.affine_rigid_eventually
