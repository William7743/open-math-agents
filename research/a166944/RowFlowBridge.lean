import RowFlow

/-! Rewriting odd-jump bounds using the modulo-three offset flow. -/

open scoped BigOperators
open OeisA166944

namespace RowFlow

private theorem card_filter_eq_sum (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, ind (p x) := by
  simp only [ind]
  rw [← Finset.sum_filter]
  simp

theorem odd_jump_bound_iff (b e B : ℕ) (hb : 2 ≤ b) (hbe : b ≤ e) :
    (((Finset.Ioc b e).filter (fun n => 1 < d n)).filter
      (fun n => n % 2 ≠ 0)).card ≤ B ↔
    ((Finset.Ioc b e).filter
      (fun n => n % 2 ≠ 0 ∧ 1 < d n ∧ d n % 3 ≠ 0)).card +
      ((Finset.Ioc b e).filter (fun n => offset (n - 1) % 3 = 1 ∧ d n % 3 = 2)).card +
      ind (offset b % 3 = 2) ≤
    B + ((Finset.Ioc b e).filter (fun n => offset (n - 1) % 3 = 2 ∧ d n % 3 = 2)).card +
      ind (offset e % 3 = 2) := by
  have hflow := oeis_window b e hb hbe
  rw [Finset.filter_filter]
  simp only [card_filter_eq_sum]
  have hsplit :
      (∑ n ∈ Finset.Ioc b e, ind (1 < d n ∧ n % 2 ≠ 0)) =
      (∑ n ∈ Finset.Ioc b e, ind (n % 2 ≠ 0 ∧ 1 < d n ∧ d n % 3 ≠ 0)) +
      (∑ n ∈ Finset.Ioc b e, ind (n % 2 ≠ 0 ∧ d n % 3 = 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hg : 0 < d n := by
      have hbn := (Finset.mem_Ioc.mp hn).1
      have hrec : a n = a (n - 1) + (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
        simp only [a, Nat.add_sub_cancel]
        split <;> rfl
      unfold d
      rw [hrec, Nat.add_sub_cancel_left]
      apply Nat.gcd_pos_of_pos_left
      split <;> omega
    by_cases ho : n % 2 ≠ 0 <;> by_cases hm : d n % 3 = 0 <;>
      by_cases hd : 1 < d n <;> simp [ind, ho, hm, hd]
    omega
  omega

end RowFlow
