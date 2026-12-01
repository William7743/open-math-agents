import Mathlib

namespace GreenCommon

private theorem sqrt_mul_sqrt_of_isSquare {n : ℕ} (h : IsSquare n) :
    n.sqrt * n.sqrt = n := by
  obtain ⟨r, rfl⟩ := h
  rw [Nat.sqrt_eq]

open scoped Classical in
/-- Common square shifts inject into the divisors of the difference of the shifts. -/
theorem card_square_shifts_le_divisors (A : Finset ℕ) {y z : ℕ} (hyz : y < z) :
    (A.filter fun x => IsSquare (x + y) ∧ IsSquare (x + z)).card ≤
      (z - y).divisors.card := by
  let d (x : ℕ) := (x + z).sqrt - (x + y).sqrt
  let s (x : ℕ) := (x + z).sqrt + (x + y).sqrt
  have hdiff : z - y ≠ 0 := by omega
  have hle (x : ℕ) : (x + y).sqrt ≤ (x + z).sqrt :=
    Nat.sqrt_le_sqrt (by omega)
  have hfactor (x : ℕ) (hy : IsSquare (x + y)) (hz : IsSquare (x + z)) :
      d x * s x = z - y := by
    dsimp [d, s]
    rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add, mul_comm (x + y).sqrt (x + z).sqrt]
    have hx := sqrt_mul_sqrt_of_isSquare hy
    have hx' := sqrt_mul_sqrt_of_isSquare hz
    omega
  refine Finset.card_le_card_of_injOn d ?_ ?_
  · intro x hx
    obtain ⟨_, hy, hz⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    exact Nat.mem_divisors.mpr ⟨⟨s x, (hfactor x hy hz).symm⟩, hdiff⟩
  · intro x hx w hw hsame
    obtain ⟨_, hxy, hxz⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨_, hwy, hwz⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
    have hfx := hfactor x hxy hxz
    have hfw := hfactor w hwy hwz
    have hd : d x ≠ 0 := by
      intro h
      exact hdiff (by simpa [h] using hfx.symm)
    have hs : s x = s w := by
      apply mul_left_cancel₀ hd
      calc
        d x * s x = z - y := hfx
        _ = d w * s w := hfw.symm
        _ = d x * s w := by rw [hsame]
    have hlx := hle x
    have hlw := hle w
    have hr : (x + y).sqrt = (w + y).sqrt := by
      dsimp [d] at hsame
      dsimp [s] at hs
      omega
    have hqx := sqrt_mul_sqrt_of_isSquare hxy
    have hqw := sqrt_mul_sqrt_of_isSquare hwy
    rw [hr, hqw] at hqx
    omega

end GreenCommon

#print axioms GreenCommon.card_square_shifts_le_divisors
