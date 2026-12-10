import OMAReductions.R_oeis_a352148_R1

namespace A352148
open OMA.S_oeis_a352148

private theorem allowed_five_mul {n : ℕ}
    (hn : ∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = 1) :
    ∀ x ∈ Nat.digits 10 (5 * n), x = 0 ∨ x = 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz]
    obtain ⟨hr, ht⟩ := (allowed_step 1 n).1 hn
    have he : 5 * n = 5 * (n % 10) + 10 * (5 * (n / 10)) := by
      calc
        5 * n = 5 * (n % 10 + 10 * (n / 10)) :=
          congrArg (5 * ·) (Nat.mod_add_div n 10).symm
        _ = _ := by ring
    have htail := ih (n / 10) (Nat.div_lt_self (by omega) (by decide)) ht
    rw [he]
    exact (allowed_cons (by omega)).2 ⟨by omega, htail⟩

private theorem odd_mask_last {h k : ℕ} (hk : 1 ≤ k) :
    (h + 10 ^ k * h ^ 2) % 10 = h % 10 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hm : h + 10 ^ (1 + j) * h ^ 2 = h + 10 * (10 ^ j * h ^ 2) := by
    rw [pow_add, pow_one, Nat.mul_assoc]
  rw [hm]
  omega

/-- For a shifted odd core, the triangular-number digit test is a mask test. -/
theorem odd_shift_iff_mask {h k : ℕ} (hk : 1 ≤ k) (ho : h % 2 = 1) :
    P (h * 10 ^ k) ↔ (∀ x ∈ Nat.digits 10 (h + 10 ^ k * h ^ 2), x = 0 ∨ x = 1) := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  have hk' : k = j + 1 := by omega
  let n := h + 10 ^ k * h ^ 2
  have he : (h * 10 ^ k) * (h * 10 ^ k + 1) / 2 = 10 ^ j * (5 * n) := by
    dsimp [n]
    rw [hk', triangular_shift]
    ring
  constructor
  · rintro ⟨d, hd⟩
    change (∀ x ∈ Nat.digits 10 ((h * 10 ^ k) * (h * 10 ^ k + 1) / 2),
      x = 0 ∨ x = d) at hd
    rw [he, allowed_shift] at hd
    have hnmod : n % 10 = h % 10 := odd_mask_last hk
    have hu : (5 * n) % 10 = 5 := by omega
    have hd5 : d = 5 := by
      have := ((allowed_step d _).1 hd).1
      omega
    subst d
    obtain ⟨m, hm, hmask⟩ := mask_of_allowed hd
    have hnm : n = m := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) hm
    change ∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = 1
    rwa [hnm]
  · intro hm
    refine ⟨5, ?_⟩
    rw [he, allowed_shift]
    exact allowed_five_mul hm

theorem odd_shift_core_last {h k : ℕ} (hk : 1 ≤ k) (ho : h % 2 = 1)
    (hp : P (h * 10 ^ k)) : h % 10 = 1 := by
  have hm := (odd_shift_iff_mask hk ho).1 hp
  have hl := ((allowed_step 1 _).1 hm).1
  rw [odd_mask_last hk] at hl
  omega

#print axioms odd_shift_iff_mask
#print axioms odd_shift_core_last

end A352148

