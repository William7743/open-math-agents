import Radix

open Finset

namespace Round18

/-- The number of ordered triples of indices below `L` whose exponents sum to `k`. -/
def tripleCount (u v w : ℕ → ℕ) (L k : ℕ) : ℕ :=
  ∑ x ∈ range L, ∑ y ∈ range L, ∑ z ∈ range L,
    if u x + v y + w z = k then 1 else 0

/-- The product of the three sums of powers of `b` truncated at `L`. -/
def packedProduct (u v w : ℕ → ℕ) (L b : ℕ) : ℕ :=
  (∑ x ∈ range L, b ^ u x) * (∑ y ∈ range L, b ^ v y) * (∑ z ∈ range L, b ^ w z)

/-- Group the contributions to the product by their total exponent. -/
theorem packedProduct_eq_sum (u v w : ℕ → ℕ) {L D b : ℕ}
    (hdeg : ∀ x < L, ∀ y < L, ∀ z < L, u x + v y + w z < D) :
    packedProduct u v w L b = ∑ k ∈ range D, tripleCount u v w L k * b ^ k := by
  calc
    packedProduct u v w L b = ∑ x ∈ range L, ∑ y ∈ range L, ∑ z ∈ range L,
        b ^ (u x + v y + w z) := by
      unfold packedProduct
      rw [Finset.sum_mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum, pow_add]
    _ = ∑ x ∈ range L, ∑ y ∈ range L, ∑ z ∈ range L, ∑ k ∈ range D,
        (if u x + v y + w z = k then 1 else 0) * b ^ k := by
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
        Finset.sum_congr rfl fun z hz ↦ ?_
      have hmem := mem_range.mpr (hdeg x (mem_range.mp hx) y (mem_range.mp hy) z (mem_range.mp hz))
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, if_pos hmem]
    _ = ∑ k ∈ range D, tripleCount u v w L k * b ^ k := by
      unfold tripleCount
      simp_rw [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm

/-- If every coefficient is below the base, the packed product's digit is the triple count. -/
theorem packed_digit (u v w : ℕ → ℕ) {L D b n : ℕ}
    (hb : 2 ≤ b) (hn : n < D)
    (hdeg : ∀ x < L, ∀ y < L, ∀ z < L, u x + v y + w z < D)
    (hcount : ∀ k < D, tripleCount u v w L k < b) :
    packedProduct u v w L b / b ^ n % b = tripleCount u v w L n := by
  rw [packedProduct_eq_sum u v w hdeg]
  exact Radix.sum_range_div_pow_mod hb (tripleCount u v w L) hcount hn

/-- Global bounds on the triple counts suffice at every digit. -/
theorem packed_digit_of_count_lt (u v w : ℕ → ℕ) {L b n : ℕ}
    (hb : 2 ≤ b) (hcount : ∀ k, tripleCount u v w L k < b) :
    packedProduct u v w L b / b ^ n % b = tripleCount u v w L n := by
  let D := (∑ x ∈ range L, u x) + (∑ y ∈ range L, v y) + (∑ z ∈ range L, w z) + n + 1
  refine packed_digit u v w hb (D := D) (by dsimp [D]; omega) ?_ (fun k _ ↦ hcount k)
  intro x hx y hy z hz
  have hu : u x ≤ ∑ i ∈ range L, u i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (u i)) (mem_range.mpr hx)
  have hv : v y ≤ ∑ i ∈ range L, v i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (v i)) (mem_range.mpr hy)
  have hw : w z ≤ ∑ i ∈ range L, w i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (w i)) (mem_range.mpr hz)
  dsimp [D]
  omega

#print axioms packedProduct_eq_sum
#print axioms packed_digit
#print axioms packed_digit_of_count_lt

end Round18
