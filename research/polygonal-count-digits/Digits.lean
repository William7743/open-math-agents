import Box
import Packed

/-! Simultaneous extraction of polygonal representation counts from integer products. -/

namespace PolygonalDigits
open OeisA160324
open Round18

/-- The radix exceeds every coefficient of the product for this entire box. -/
theorem radix_bound (s : ℕ) : (2^s : ℕ)^2 < 2^(2*s+1) := by
  rw [show 2*s+1 = s*2+1 by omega, pow_succ 2 (s*2), pow_mul]
  have h : 0 < (2^s : ℕ)^2 := by positivity
  omega

/-- Extract a coefficient with no carries from either neighboring coefficients or the high tail. -/
theorem extract (s n : ℕ) (hn : n.sqrt + 2 ≤ 2^s) :
    packedProduct (fun x => x^2) OeisA160324.pentagonal hexagonal (2^s) (2^(2*s+1)) /
      (2^(2*s+1))^n % (2^(2*s+1)) = a n := by
  have hb : 2 ≤ (2:ℕ)^(2*s+1) := by
    rw [pow_succ]
    have h : 0 < (2:ℕ)^(2*s) := by positivity
    omega
  rw [packed_digit_of_count_lt _ _ _ hb]
  · exact OMA.Box.countBox_eq_a hn
  · intro k
    exact (OMA.Box.countBox_le (2^s) k).trans_lt (radix_bound s)

/-- A version of the coefficient identity exposing only the original polygonal functions. -/
theorem read_count (s n : ℕ) (hn : n.sqrt + 2 ≤ 2^s) :
    ((∑ x ∈ Finset.range (2^s), (2^(2*s+1))^(x^2)) *
     (∑ y ∈ Finset.range (2^s), (2^(2*s+1))^(OeisA160324.pentagonal y)) *
     (∑ z ∈ Finset.range (2^s), (2^(2*s+1))^(hexagonal z))) /
      (2^(2*s+1))^n % (2^(2*s+1)) = a n :=
  extract s n hn

/-- All coefficients in this prefix are already the unrestricted representation counts. -/
theorem stable_prefix (s n : ℕ) (hn : n < (2^s-1)^2) :
    packedProduct (fun x => x^2) OeisA160324.pentagonal hexagonal (2^s) (2^(2*s+1)) /
      (2^(2*s+1))^n % (2^(2*s+1)) = a n := by
  have hs := Nat.sqrt_lt'.mpr hn
  apply extract
  omega

/-- The dyadic box sizes eventually include any given index. -/
theorem occurs_in_prefix (n : ℕ) : ∃ s : ℕ, n < ((2:ℕ)^s-1)^2 := by
  refine ⟨n+2,Nat.sqrt_lt'.mp ?_⟩
  have h := Nat.lt_two_pow_self (n := n+2)
  have t := Nat.sqrt_le_self n
  omega

end PolygonalDigits

#print axioms PolygonalDigits.extract
#print axioms PolygonalDigits.stable_prefix

