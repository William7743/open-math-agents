import FiniteWindow
import NegativeWindow
import RowBound
import Dyadic
import OMAReductions.R_OeisA212496_conjecture_6_R1_H2_R1

namespace OMA.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1

/-- A rounded consequence of the finite minimum in Mossinghoff and Trudgian,
Theorem 1.2(d), arXiv:2007.14537. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 750000000000000 →
  -(5/2 : ℝ) ≤ (OeisA212496.b m : ℝ) * Real.sqrt (m : ℝ)

/-- The remaining mesh test is restricted to endpoints beyond the published
range, preceded by a negative stretch. At large double logarithm the entire
row must be negative before this test is needed. -/
def H2 : Prop := ∀ j i : ℕ, 250000 ≤ j → i < 20001 →
  let q := 10000 * j^2
  let a := q + i*j
  let m := a + j
  750000000000000 < m →
  (∀ n : ℕ, q ≤ n → n ≤ m → m ≤ n + 100*j → OeisA212496.b n < 0) →
  (300 ≤ Real.log (Real.log (q : ℝ)) →
    ∀ n : ℕ, q ≤ n → n ≤ q + 20001*j → OeisA212496.b n < 0) →
  let T := fun x : ℕ => ∑ k ∈ Finset.Icc 1 x,
      (ArithmeticFunction.liouville k : ℚ) / (k : ℚ)
  ((T m + T (m / 2) : ℚ) : ℝ) <
    Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) - (j : ℝ) / (a : ℝ)

theorem main : H1 → H2 → OMA.R_OeisA212496_conjecture_6_R1_H2_R1.H2 := by
  intro finite tail j i hj hi
  let q := 10000 * j^2
  let m := q + i*j + j
  by_cases hm : m ≤ 750000000000000
  · exact Window19.good_of_endpoint_le finite hj hi hm
  by_cases hc : ∀ n : ℕ, q ≤ n → n ≤ m → m ≤ n + 100*j → OeisA212496.b n < 0
  · by_cases hr : 300 ≤ Real.log (Real.log (q : ℝ)) →
        ∀ n : ℕ, q ≤ n → n ≤ q + 20001*j → OeisA212496.b n < 0
    · have he := tail j i hj hi (by omega) hc hr
      let a := q + i*j
      change ((SunDyadic.T m + SunDyadic.T (m/2) : ℚ) : ℝ) <
        Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) - (j : ℝ) / (a : ℝ) at he
      change -Real.log (Real.log (a : ℝ)) / Real.sqrt (m : ℝ) + (j : ℝ) / (a : ℝ) <
        (OeisA212496.b m : ℝ)
      rw [SunDyadic.b_eq_neg_T_sub_T]
      push_cast at he ⊢
      rw [neg_div]
      linarith only [he]
    · push Not at hr
      obtain ⟨hl,n,hn,hn',hb⟩ := hr
      exact RowBounds.good_of_nonneg hj hi hn hn' hb hl
  · push Not at hc
    obtain ⟨n,hn,hn',hd,hb⟩ := hc
    exact Window19.good_of_nearby_nonnegative hj hi hn hn' hd hb

end OMA.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1

#print axioms OMA.R_OeisA212496_conjecture_6_R1_H2_R1_H2_R1.main
