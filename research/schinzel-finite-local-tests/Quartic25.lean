import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace Quartic25

variable {q : ℕ} [Fact q.Prime]

private theorem two_ne_zero (hq : 2 < q) : (2 : ZMod q) ≠ 0 := by
  intro h
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
  exact (Nat.not_le_of_gt hq) (Nat.le_of_dvd (by decide) hd)

private theorem scaled_fourth (hq : 2 < q) (x : ZMod q) :
    x ^ 4 + 16 = 0 ↔ (x / 2) ^ 4 = -1 := by
  rw [div_pow, div_eq_iff (pow_ne_zero _ (two_ne_zero hq))]
  norm_num
  exact add_eq_zero_iff_eq_neg

private theorem order_eq_eight (hq : 2 < q) {y : ZMod q} (hy : y ^ 4 = -1) :
    orderOf y = 8 := by
  let : Fact (2 < q) := ⟨hq⟩
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0 < 8)
  · rw [show 8 = 4 * 2 by decide, pow_mul, hy]
    ring
  · intro p hp hd
    have hd' : p ∣ 2 ^ 3 := hd
    have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd')
    subst p
    change y ^ 4 ≠ 1
    rw [hy]
    exact ZMod.neg_one_ne_one

theorem mod_eight_of_quartic_root (hq : 2 < q) {x : ZMod q} (hx : x ^ 4 + 16 = 0) :
    q % 8 = 1 := by
  have hy := (scaled_fourth hq x).mp hx
  have hne : x / 2 ≠ 0 := by
    intro h
    simp [h] at hy
  have hd : 8 ∣ q - 1 := by
    rw [← order_eq_eight hq hy]
    exact ZMod.orderOf_dvd_card_sub_one hne
  have hm := Nat.dvd_iff_mod_eq_zero.mp hd
  omega

private theorem exists_order_eight (h : q % 8 = 1) : ∃ y : ZMod q, orderOf y = 8 := by
  have hd : 8 ∣ q - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  obtain ⟨g, hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (ZMod q)ˣ))
  have hg' : orderOf g = q - 1 := by
    simpa only [Nat.card_eq_fintype_card, ZMod.card_units] using hg
  have hq := (Fact.out : q.Prime).one_lt
  have hg0 : orderOf g ≠ 0 := by omega
  let u := g ^ (orderOf g / 8)
  have hu : orderOf u = 8 := orderOf_pow_orderOf_div hg0 (hg' ▸ hd)
  refine ⟨(u : ZMod q), ?_⟩
  simpa only [orderOf_units] using hu

private theorem fourth_eq_neg_one {y : ZMod q} (hy : orderOf y = 8) : y ^ 4 = -1 := by
  have h8 : y ^ 8 = 1 := hy ▸ pow_orderOf_eq_one y
  have h4 : y ^ 4 ≠ 1 := by
    intro he
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [hy] at hd
    exact (by decide : ¬ 8 ∣ 4) hd
  have hs : (y ^ 4 - 1) * (y ^ 4 + 1) = 0 := by
    calc
      _ = y ^ 8 - 1 := by ring
      _ = 0 := by rw [h8, sub_self]
  exact add_eq_zero_iff_eq_neg.mp
    ((mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr h4))

open Polynomial in
private theorem quartic_card_le_four [NeZero q] :
    (Finset.univ.filter (fun x : ZMod q => x ^ 4 + 16 = 0)).card ≤ 4 := by
  have he :
      Finset.univ.filter (fun x : ZMod q => x ^ 4 + 16 = 0) =
        (nthRoots 4 (-16 : ZMod q)).toFinset := by
    ext x
    simp [mem_nthRoots, add_eq_zero_iff_eq_neg]
  rw [he]
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots _ _)

theorem quartic_root_count (hq : 2 < q) :
    (Finset.univ.filter (fun x : ZMod q => x ^ 4 + 16 = 0)).card =
      if q % 8 = 1 then 4 else 0 := by
  split_ifs with h
  · obtain ⟨y, hy⟩ := exists_order_eight h
    have hy4 := fourth_eq_neg_one hy
    let f : ℕ → ZMod q := fun i => 2 * y * (y ^ 2) ^ i
    have hy0 : y ≠ 0 := by
      intro he
      simp [he] at hy4
    have hy2 : orderOf (y ^ 2) = 4 := by
      rw [orderOf_pow_of_dvd (by decide : 2 ≠ 0) (by rw [hy]; decide), hy]
    refine le_antisymm quartic_card_le_four ?_
    have hle := Finset.card_le_card_of_injOn (s := Finset.range 4)
      (t := Finset.univ.filter (fun x : ZMod q => x ^ 4 + 16 = 0)) f ?_ ?_
    · simpa only [Finset.card_range] using hle
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      apply (scaled_fourth hq _).mpr
      have he : f i / 2 = y * (y ^ 2) ^ i := by
        apply (div_eq_iff (two_ne_zero hq)).mpr
        simp only [f]
        ring
      rw [he, mul_pow, hy4, pow_right_comm (y ^ 2) i 4, ← pow_mul y 2 4]
      rw [show 2 * 4 = 8 by decide, ← hy, pow_orderOf_eq_one, one_pow, mul_one]
    · intro i hi j hj hij
      have hi' : i ∈ Set.Iio (orderOf (y ^ 2)) := by
        simpa only [hy2, Set.mem_Iio, Finset.mem_coe, Finset.mem_range] using hi
      have hj' : j ∈ Set.Iio (orderOf (y ^ 2)) := by
        simpa only [hy2, Set.mem_Iio, Finset.mem_coe, Finset.mem_range] using hj
      apply pow_injOn_Iio_orderOf hi' hj'
      exact mul_left_cancel₀ (mul_ne_zero (two_ne_zero hq) hy0) hij
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact h (mod_eight_of_quartic_root hq (Finset.mem_filter.mp hx).2)

theorem local_exclusion_count (hq : 2 < q) :
    (Finset.univ.filter (fun x : ZMod q => x * (x ^ 4 + 16) = 0)).card =
      if q % 8 = 1 then 5 else 1 := by
  have he :
      Finset.univ.filter (fun x : ZMod q => x * (x ^ 4 + 16) = 0) =
        insert 0 (Finset.univ.filter (fun x : ZMod q => x ^ 4 + 16 = 0)) := by
    ext x
    simp [mul_eq_zero]
  have h16 : (16 : ZMod q) ≠ 0 := by
    simpa only [show (2 : ZMod q) ^ 4 = 16 by ring] using pow_ne_zero 4 (two_ne_zero hq)
  rw [he, Finset.card_insert_of_notMem (by simpa using h16), quartic_root_count hq]
  split_ifs <;> decide

theorem local_exclusion_count_two :
    (Finset.univ.filter (fun x : ZMod 2 => x * (x ^ 4 + 16) = 0)).card = 1 := by
  decide

end Quartic25
