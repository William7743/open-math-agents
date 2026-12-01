import Mathlib

namespace GreenWedge

/-- Bound the square of the edge count by the edge count and the maximum codegree. -/
theorem edge_count_sq_le (A : Finset ℕ) (S : ℕ → Finset ℕ) (T : ℕ)
    (hS : ∀ x ∈ A, S x ⊆ A)
    (hcodeg : ∀ y ∈ A, ∀ z ∈ A, y ≠ z →
      (A.filter fun x => y ∈ S x ∧ z ∈ S x).card ≤ T) :
    (∑ x ∈ A, (S x).card) ^ 2 ≤
      A.card * (∑ x ∈ A, (S x).card) + A.card ^ 3 * T := by
  let I (x y : ℕ) : ℕ := if y ∈ S x then 1 else 0
  let C (y z : ℕ) : ℕ := ∑ x ∈ A, I x y * I x z
  have hrow (x : ℕ) (hx : x ∈ A) : (∑ y ∈ A, I x y) = (S x).card := by
    have hfilter : A.filter (fun y => y ∈ S x) = S x := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hy => ⟨hS x hx hy, hy⟩⟩
    simp only [I]
    rw [← Finset.sum_filter, hfilter]
    simp
  have hcommon (y z : ℕ) :
      C y z = (A.filter fun x => y ∈ S x ∧ z ∈ S x).card := by
    change (∑ x ∈ A, I x y * I x z) = _
    calc
      _ = ∑ x ∈ A, (if y ∈ S x ∧ z ∈ S x then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hy : y ∈ S x <;> by_cases hz : z ∈ S x <;> simp [I, hy, hz]
      _ = _ := by rw [← Finset.sum_filter]; simp
  have hdiag : (∑ y ∈ A, C y y) = ∑ x ∈ A, (S x).card := by
    have hsquare (x y : ℕ) : I x y * I x y = I x y := by
      by_cases h : y ∈ S x <;> simp [I, h]
    simp only [C, hsquare]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl hrow
  have hdouble : (∑ x ∈ A, (S x).card ^ 2) = ∑ y ∈ A, ∑ z ∈ A, C y z := by
    calc
      _ = ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ A, I x y * I x z := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [← hrow x hx, pow_two, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        exact Finset.sum_comm
  have hbound :
      (∑ y ∈ A, ∑ z ∈ A, C y z) ≤ (∑ x ∈ A, (S x).card) + A.card ^ 2 * T := by
    calc
      _ ≤ ∑ y ∈ A, (C y y + A.card * T) := by
        apply Finset.sum_le_sum
        intro y hy
        calc
          _ ≤ ∑ z ∈ A, ((if z = y then C y y else 0) + T) := by
            apply Finset.sum_le_sum
            intro z hz
            by_cases heq : z = y
            · subst z
              simp
            · simpa [heq, hcommon] using hcodeg y hy z hz (Ne.symm heq)
          _ = _ := by simp [Finset.sum_add_distrib, hy]
      _ = _ := by
        rw [Finset.sum_add_distrib, hdiag]
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        ring
  calc
    _ ≤ A.card * ∑ x ∈ A, (S x).card ^ 2 := by
      simpa using (sq_sum_le_card_mul_sum_sq (s := A) (f := fun x => (S x).card))
    _ ≤ A.card * ((∑ x ∈ A, (S x).card) + A.card ^ 2 * T) := by
      rw [hdouble]
      exact Nat.mul_le_mul_left _ hbound
    _ = _ := by ring

end GreenWedge

