import OddMask
import Mathlib.Data.Finset.Card

namespace A352148
open OMA.S_oeis_a352148

private def decimalMasks : ℕ → Finset ℕ
  | 0 => {0}
  | w + 1 => (decimalMasks w).image (fun n => 10 * n) ∪
      (decimalMasks w).image (fun n => 1 + 10 * n)

private theorem decimalMasks_card (w : ℕ) : (decimalMasks w).card ≤ 2 ^ w := by
  induction w with
  | zero => simp [decimalMasks]
  | succ w ih =>
    rw [decimalMasks, pow_succ]
    calc
      _ ≤ ((decimalMasks w).image (fun n => 10 * n)).card +
            ((decimalMasks w).image (fun n => 1 + 10 * n)).card := Finset.card_union_le _ _
      _ ≤ 2 ^ w * 2 := by
        have h0 := Finset.card_image_le (s := decimalMasks w) (f := fun n => 10 * n)
        have h1 := Finset.card_image_le (s := decimalMasks w) (f := fun n => 1 + 10 * n)
        omega

private theorem mem_decimalMasks {w n : ℕ} (hn : n < 10 ^ w)
    (hm : ∀ d ∈ Nat.digits 10 n, d = 0 ∨ d = 1) : n ∈ decimalMasks w := by
  induction w generalizing n with
  | zero =>
    have hz : n = 0 := by simpa using hn
    simp [decimalMasks, hz]
  | succ w ih =>
    obtain ⟨hd, ht⟩ := (allowed_step 1 n).1 hm
    have hq : n / 10 < 10 ^ w := by rw [pow_succ] at hn; omega
    have hn' := Nat.mod_add_div n 10
    rw [decimalMasks]
    rcases hd with hd | hd
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨n / 10, ih hq ht, by omega⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n / 10, ih hq ht, by omega⟩)

/-- A mask with at most `w` digits and units digit one belongs to a family of
at most `2^(w-1)` residues. -/
theorem decimal_one_mask_cover {w : ℕ} (hw : 1 ≤ w) :
    ∃ T : Finset ℕ, T.card ≤ 2 ^ (w - 1) ∧
      ∀ n < 10 ^ w, n % 10 = 1 →
        (∀ d ∈ Nat.digits 10 n, d = 0 ∨ d = 1) → n ∈ T := by
  refine ⟨(decimalMasks (w - 1)).image (fun n => 1 + 10 * n),
    Finset.card_image_le.trans (decimalMasks_card _), ?_⟩
  intro n hn hu hm
  have hq : n / 10 < 10 ^ (w - 1) := by
    have hw' : 10 ^ w = 10 ^ (w - 1) * 10 := by
      rw [← pow_succ, show w - 1 + 1 = w by omega]
    omega
  exact Finset.mem_image.mpr ⟨n / 10, mem_decimalMasks hq ((allowed_step 1 n).1 hm).2,
    by have := Nat.mod_add_div n 10; omega⟩

/-- Injectivity of the mask map on residues transfers the mask count to odd cores. -/
theorem odd_shift_residue_cover_of_injOn {k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w)
    (hinj : Set.InjOn (fun n : ℕ => (n + 10 ^ k * n ^ 2) % 10 ^ w)
      {n | n < 10 ^ w}) :
    ∃ S : Finset ℕ, S.card ≤ 2 ^ (w - 1) ∧ (∀ n ∈ S, n < 10 ^ w) ∧
      ∀ h : ℕ, h % 2 = 1 → P (h * 10 ^ k) → h % 10 ^ w ∈ S := by
  obtain ⟨T, hcard, hT⟩ := decimal_one_mask_cover hw
  let Q : ℕ := 10 ^ w
  let f (n : ℕ) : ℕ := (n + 10 ^ k * n ^ 2) % Q
  let S : Finset ℕ := (Finset.range Q).filter (fun n => f n ∈ T)
  have hS {n : ℕ} (hn : n ∈ S) : n < Q ∧ f n ∈ T := by simpa [S] using hn
  have hST : S.card ≤ T.card :=
    Finset.card_le_card_of_injOn f (fun _ hn => (hS hn).2)
      (fun _ ha _ hb hf => hinj (hS ha).1 (hS hb).1 hf)
  refine ⟨S, hST.trans hcard, fun _ hn => (hS hn).1, ?_⟩
  intro h ho hp
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hrem := Nat.mod_lt h hQ
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr hrem, ?_⟩
  have he : f (h % Q) = f h :=
    (Nat.mod_modEq h Q).add (((Nat.mod_modEq h Q).pow 2).mul_left (10 ^ k))
  rw [he]
  apply hT _ (Nat.mod_lt _ hQ)
  · have hw10 : 10 ∣ Q := dvd_pow_self _ (by omega)
    have hk10 : 10 ∣ (10 : ℕ) ^ k := dvd_pow_self _ (by omega)
    rw [show f h % 10 = (h + 10 ^ k * h ^ 2) % 10 from Nat.mod_mod_of_dvd _ hw10,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd (hk10.trans (dvd_mul_right _ _)),
      add_zero, Nat.mod_mod]
    exact odd_shift_core_last hk ho hp
  · have hm := (odd_shift_iff_mask hk ho).1 hp
    let m := h + 10 ^ k * h ^ 2
    have hs := (allowed_blocks (d := 1) (u := m / Q) w (Nat.mod_lt m hQ)).1
    rw [Nat.mod_add_div] at hs
    exact (hs hm).1

#print axioms decimal_one_mask_cover
#print axioms odd_shift_residue_cover_of_injOn

end A352148
