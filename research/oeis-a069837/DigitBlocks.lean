import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace DigitBlocks

/-- The numeral with all digits equal to two except its units digit, which is three. -/
def base (n : ℕ) : ℕ := 2 * (∑ i ∈ Finset.range n, 10 ^ i) + 1

theorem base_succ (n : ℕ) : base (n + 1) = base n + 2 * 10 ^ n := by
  simp only [base, Finset.sum_range_succ, Nat.mul_add]
  omega

private theorem digits_sum (n : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i, i < n → d i = 2 ∨ d i = 3) :
    Nat.digits 10 (∑ i ∈ Finset.range n, d i * 10 ^ i) =
      (List.range n).map d := by
  induction n generalizing d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', List.range_succ_eq_map, List.map_cons, List.map_map]
    have htail : (∑ i ∈ Finset.range n, d (i + 1) * 10 ^ (i + 1)) =
        10 * (∑ i ∈ Finset.range n, d (i + 1) * 10 ^ i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ring
    rw [htail, pow_zero, mul_one, add_comm]
    rw [Nat.digits_add 10 (by decide) _ _ (by rcases hd 0 (by omega) with h | h <;> omega)
      (Or.inl (by rcases hd 0 (by omega) with h | h <;> omega))]
    congr 1
    exact ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega))

/-- Change the digits at positions `t, 2*t, ..., k*t` to three. -/
theorem exists_number (n t k : ℕ) (hn : 0 < n) (ht : 0 < t) (hkt : k * t < n) :
    ∃ N : ℕ, (Nat.digits 10 N).length = n ∧
      (∀ d ∈ Nat.digits 10 N, d = 2 ∨ d = 3) ∧ N % 10 = 3 ∧
      N = base n + ∑ i ∈ Finset.range k, 10 ^ ((i + 1) * t) := by
  let S := (Finset.range k).image (fun i => (i + 1) * t)
  have hS : S ⊆ Finset.range n := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range] at hi ⊢
    exact (Nat.mul_le_mul_right t (by omega : i + 1 ≤ k)).trans_lt hkt
  have h0 : 0 ∉ S := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    exact (Nat.mul_pos (by omega) ht).ne' hi
  let d (i : ℕ) : ℕ := 2 + (if i = 0 then 1 else 0) + (if i ∈ S then 1 else 0)
  have hd (i : ℕ) : d i = 2 ∨ d i = 3 := by
    by_cases hi : i = 0
    · subst i
      simp [d, h0]
    · by_cases hS' : i ∈ S <;> simp [d, hi, hS']
  let N := ∑ i ∈ Finset.range n, d i * 10 ^ i
  have hdigits : Nat.digits 10 N = (List.range n).map d :=
    digits_sum n d (fun i _ => hd i)
  refine ⟨N, by simp [hdigits], ?_, ?_, ?_⟩
  · rw [hdigits]
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hd i
  · rw [← Nat.head!_digits (by decide : 10 ≠ 1), hdigits]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [List.range_succ_eq_map, d, h0]
  · have hone : ∑ i ∈ Finset.range n, (if i = 0 then 1 else 0) * 10 ^ i = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi
        simp [hi]
      · simp [hn]
    have hsum : ∑ i ∈ Finset.range n, (if i ∈ S then 1 else 0) * 10 ^ i =
        ∑ i ∈ Finset.range k, 10 ^ ((i + 1) * t) := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hfilter : (Finset.range n).filter (fun i => i ∈ S) = S := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨And.right, fun hi => ⟨hS hi, hi⟩⟩
      rw [hfilter, Finset.sum_image]
      intro i _ j _ hij
      simpa using (Nat.eq_of_mul_eq_mul_right ht hij)
    simp only [N, d, add_mul, Finset.sum_add_distrib, hone, hsum, ← Finset.mul_sum, base]

end DigitBlocks
