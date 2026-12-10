import Coprime

namespace PrimeGap
open OMA.S_oeis_a068192

def width (n : ℕ) := (2 * Nat.sqrt (Nat.sqrt (n ^ 3)) + 1)^2

theorem width_mono : Monotone width := by
  intro m n h
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.pow_le_pow_left h 3)))) _) 2

theorem width_ge_three {n : ℕ} (hn : 1000 ≤ n) : 3 ≤ width n := by
  exact (by decide : 3 ≤ width 1).trans (width_mono (by omega : 1≤n))

theorem width_le_square (n : ℕ) : width n ≤ (2*n+1)^2 := by
  have cube : n^3 ≤ (n^2)^2 := by
    by_cases hz : n=0
    · simp [hz]
    · calc
        n^3 ≤ n^3 * n := Nat.le_mul_of_pos_right _ (by omega)
        _ = (n^2)^2 := by ring
  have h := Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt cube)
  have hh : Nat.sqrt (Nat.sqrt ((n^2)^2)) = n := by simp
  rw [hh] at h
  exact Nat.pow_le_pow_left (by omega) 2

private theorem square_le_exp (n : ℕ) (hn : 10 ≤ n) : (2*n+1)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    calc
      (2*(n+1)+1)^2 ≤ (2*n+1)^2 * 2 := by nlinarith
      _ ≤ 2^n * 2 := Nat.mul_le_mul_right 2 ih

theorem width_small {n : ℕ} (hn : 1000 ≤ n) :
    2 * width n ≤ 4 * ∏ i : Fin n, aSeq i.val := by
  have prod : 2^n ≤ ∏ i : Fin n, aSeq i.val := by
    calc
      (2:ℕ)^n = ∏ _ : Fin n, (2:ℕ) := by simp
      _ ≤ ∏ i : Fin n, aSeq i.val := Finset.prod_le_prod' (fun i _ => two_le_aSeq i.val)
  have := (width_le_square n).trans ((square_le_exp n (by omega)).trans prod)
  omega
end PrimeGap

#print axioms PrimeGap.width_small
