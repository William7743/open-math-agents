import Mathlib

/-!
# A two-colour count for saturated vertices in a triple system

The family T is a finset of three-element finsets. Each of the distinguished
vertices lies in n triples. Each pair of distinct distinguished vertices lies in
exactly two triples. Split the distinguished vertices into disjoint classes
A and B, and write s for the number of distinguished vertices.

The bound below holds for every such split. It does not assume any geometry.
In the radius application n is the number of points minus one. This file
establishes a combinatorial lemma only, not the 37-point selection theorem.
-/

namespace RadiusFans

open Finset
variable {α : Type*} [DecidableEq α]

theorem incidence (T : Finset (Finset α)) (S : Finset α) (w : Finset α → ℕ) :
    ∑ t ∈ T, (S ∩ t).card * w t = ∑ x ∈ S, ∑ t ∈ T with x ∈ t, w t := by
  simp_rw [sum_filter]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro t ht
  rw [← sum_filter, sum_const, smul_eq_mul]
  have : S.filter (· ∈ t) = S ∩ t := by ext; simp
  rw [this]

theorem mass (T : Finset (Finset α)) (S : Finset α) (n : ℕ)
    (h : ∀ x ∈ S, (T.filter fun t => x ∈ t).card = n) :
    ∑ t ∈ T, (S ∩ t).card = S.card * n := by
  simpa only [mul_one, sum_const, smul_eq_mul, nsmul_eq_mul] using
    (incidence T S (fun _ => 1)).trans (show
      (∑ x ∈ S, ∑ _t ∈ T.filter (fun t => x ∈ t), (1 : ℕ)) = S.card * n by
        calc
          _ = ∑ _x ∈ S, n := sum_congr rfl fun x hx => by simpa using h x hx
          _ = _ := by simp)

theorem pair_mass (T : Finset (Finset α)) (S U : Finset α) :
    ∑ t ∈ T, (S ∩ t).card * (U ∩ t).card =
      ∑ x ∈ S, ∑ y ∈ U, (T.filter fun t => x ∈ t ∧ y ∈ t).card := by
  rw [incidence T S (fun t => (U ∩ t).card)]
  apply sum_congr rfl
  intro x hx
  simpa [filter_filter] using (incidence (T.filter fun t => x ∈ t) U (fun _ => 1))

theorem moment (T : Finset (Finset α)) (S : Finset α) (n : ℕ)
    (h : ∀ x ∈ S, (T.filter fun t => x ∈ t).card = n)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (T.filter fun t => x ∈ t ∧ y ∈ t).card = 2) :
    (∑ t ∈ T, (S ∩ t).card * (S ∩ t).card) + 2 * S.card =
      S.card * (n + 2 * S.card) := by
  rw [pair_mass]
  have hc : 2 * S.card = ∑ _x ∈ S, 2 := by simp [mul_comm]
  rw [hc, ← sum_add_distrib]
  conv_rhs => rw [← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro x hx
  rw [← add_sum_erase _ _ hx]
  have ht : (T.filter fun t => x ∈ t ∧ x ∈ t).card = n := by simpa using h x hx
  rw [ht]
  have he : (∑ y ∈ S.erase x, (T.filter fun t => x ∈ t ∧ y ∈ t).card) =
      ∑ _y ∈ S.erase x, 2 := by
    apply sum_congr rfl
    intro y hy
    exact h2 x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
  rw [he, ← add_sum_erase S (fun _ => 2) hx]
  omega

theorem colored_bound (T : Finset (Finset α)) (A B : Finset α) (n : ℕ)
    (dis : Disjoint A B)
    (card : ∀ t ∈ T, t.card = 3)
    (h : ∀ x ∈ A ∪ B, (T.filter fun t => x ∈ t).card = n)
    (h2 : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y →
      (T.filter fun t => x ∈ t ∧ y ∈ t).card = 2) :
    let s := (A ∪ B).card
    5 * s ^ 2 ≤ 4 * (n + 2) * s + 12 * (T.filter fun t => t ⊆ A ∨ t ⊆ B).card := by
  let S := A ∪ B
  let mono := fun t : Finset α => t ⊆ A ∨ t ⊆ B
  have cross : (∑ t ∈ T, (A ∩ t).card * (B ∩ t).card) = A.card * (B.card * 2) := by
    rw [pair_mass]
    have he : (∑ x ∈ A, ∑ y ∈ B, (T.filter fun t => x ∈ t ∧ y ∈ t).card) =
        ∑ _x ∈ A, ∑ _y ∈ B, 2 := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      apply h2 x (mem_union_left _ hx) y (mem_union_right _ hy)
      rintro rfl
      exact disjoint_left.mp dis hx hy
    rw [he]
    simp
  have cap (t : Finset α) (ht : t ∈ T) :
      2 * ((S ∩ t).card * (S ∩ t).card) ≤ 4 * (S ∩ t).card +
        3 * ((A ∩ t).card * (B ∩ t).card) + 6 * (if mono t then 1 else 0) := by
    have hs : (S ∩ t).card = (A ∩ t).card + (B ∩ t).card := by
      unfold S
      rw [union_inter_distrib_right, card_union_of_disjoint (dis.mono (inter_subset_left) (inter_subset_left))]
    have hle := card_le_card (show S ∩ t ⊆ t from inter_subset_right)
    have ht3 := card t ht
    by_cases hm : mono t
    · rw [if_pos hm]
      have hk : (S ∩ t).card ≤ 3 := by omega
      generalize (S ∩ t).card = d at hk ⊢
      interval_cases d <;> omega
    rw [if_neg hm]
    have ha : (A ∩ t).card < 3 := by
      rw [← ht3]
      apply card_lt_card
      refine ⟨inter_subset_right, fun hsub => hm (Or.inl ?_)⟩
      exact hsub.trans inter_subset_left
    have hb : (B ∩ t).card < 3 := by
      rw [← ht3]
      apply card_lt_card
      refine ⟨inter_subset_right, fun hsub => hm (Or.inr ?_)⟩
      exact hsub.trans inter_subset_left
    rw [hs]
    generalize (A ∩ t).card = a at ha hle hs ⊢
    generalize (B ∩ t).card = b at hb hle hs ⊢
    interval_cases a <;> interval_cases b <;> omega
  have hc := sum_le_sum cap
  simp only [sum_add_distrib, ← mul_sum, cross, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hc
  have m := moment T S n h h2
  have one := mass T S n h
  have hs : S.card = A.card + B.card := card_union_of_disjoint dis
  change 5 * S.card ^ 2 ≤ 4 * (n + 2) * S.card + 12 * (T.filter mono).card
  rw [one] at hc
  have cs : 4 * (A.card * B.card) ≤ S.card ^ 2 := by
    rw [hs]
    nlinarith [sq_nonneg ((A.card : ℤ) - B.card)]
  nlinarith

/-- When all triples on saturated vertices are bichromatic, at most
four fifths of the number of points plus one can be saturated. -/
theorem no_mono_bound (T : Finset (Finset α)) (A B : Finset α) (N : ℕ)
    (dis : Disjoint A B) (card : ∀ t ∈ T, t.card = 3)
    (h : ∀ x ∈ A ∪ B, (T.filter fun t => x ∈ t).card + 1 = N)
    (h2 : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y →
      (T.filter fun t => x ∈ t ∧ y ∈ t).card = 2)
    (mixed : ∀ t ∈ T, ¬ (t ⊆ A ∨ t ⊆ B)) :
    5 * (A ∪ B).card ≤ 4 * (N + 1) := by
  by_cases hs : (A ∪ B).card = 0
  · simp [hs]
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hs)
  have hn := h x hx
  have ht := colored_bound T A B (N-1) dis card (fun y hy => by have := h y hy; omega) h2
  have he : (T.filter fun t => t ⊆ A ∨ t ⊆ B) = ∅ := by
    apply filter_eq_empty_iff.mpr
    exact mixed
  dsimp only at ht
  rw [he, card_empty, mul_zero, add_zero, sq, ← mul_assoc, show N-1+2=N+1 by omega] at ht
  exact Nat.le_of_mul_le_mul_right ht (Nat.pos_of_ne_zero hs)

theorem at_least_102 (T : Finset (Finset α)) (A B : Finset α)
    (dis : Disjoint A B) (card : ∀ t ∈ T, t.card = 3) (size : (A ∪ B).card = 37)
    (h : ∀ x ∈ A ∪ B, (T.filter fun t => x ∈ t).card = 36)
    (h2 : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y →
      (T.filter fun t => x ∈ t ∧ y ∈ t).card = 2) :
    102 ≤ (T.filter fun t => t ⊆ A ∨ t ⊆ B).card := by
  have hh := colored_bound T A B 36 dis card h h2
  dsimp only at hh
  rw [size] at hh
  omega

end RadiusFans
