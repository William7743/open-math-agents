import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

namespace OeisA80101

theorem twoPow_threePow_not_close {m n : ℕ}
    (hm : 9 < 2 ^ m) (hn : 9 < 3 ^ n)
    (hmn : 2 ^ m ≤ 3 ^ n + 4) (hnm : 3 ^ n ≤ 2 ^ m + 4) : False := by
  have hm3 : 3 ≤ m := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ 2 by omega)
    norm_num at hle
    omega
  have h8 : 2 ^ m % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (show 2 ^ 3 ∣ 2 ^ m from pow_dvd_pow 2 hm3)
  have h2 : 2 ^ m % 2 = 0 := by omega
  have h3 : 2 ^ m % 3 ≠ 0 := by
    intro h
    have hd := Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h)
    norm_num at hd
  have oddThreePow (k : ℕ) : 3 ^ k % 2 = 1 := by
    rw [Nat.pow_mod]
    simp
  have hOdd := oddThreePow n
  have hnPos : 1 ≤ n := by
    by_contra! h
    have hnZero : n = 0 := by omega
    simp [hnZero] at hn
  have hnMod3 : 3 ^ n % 3 = 0 :=
    Nat.mod_eq_zero_of_dvd (show 3 ^ 1 ∣ 3 ^ n from pow_dvd_pow 3 hnPos)
  have split : 2 ^ m + 1 = 3 ^ n ∨ 3 ^ n + 1 = 2 ^ m := by omega
  let k := n / 2
  have evenPowMod : 3 ^ (2 * k) % 8 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have oddPowMod : 3 ^ (2 * k + 1) % 8 = 3 := by
    rw [pow_succ, Nat.mul_mod, evenPowMod]
  have hnShape : n = 2 * k ∨ n = 2 * k + 1 := by
    dsimp [k]
    omega
  have hnEven : n = 2 * k := by
    rcases hnShape with h | h
    · exact h
    · rw [← h] at oddPowMod
      omega
  have heq : 3 ^ n = 2 ^ m + 1 := by
    rw [← hnEven] at evenPowMod
    omega
  have hkOdd := oddThreePow k
  have hkLarge : 3 < 3 ^ k := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    rw [hnEven, Nat.mul_comm 2 k, pow_mul] at hn
    norm_num at hsq
    omega
  have hfactor : (3 ^ k - 1) * (3 ^ k + 1) = 2 ^ m := by
    have haux : (3 ^ k - 1) * (3 ^ k + 1) + 1 = 3 ^ k * 3 ^ k := by
      calc
        _ = (3 ^ k - 1) * (3 ^ k + 1) + ((3 ^ k + 1) - 3 ^ k) := by omega
        _ = (3 ^ k - 1) * (3 ^ k + 1) + (3 ^ k + 1) - 3 ^ k := by omega
        _ = ((3 ^ k - 1) + 1) * (3 ^ k + 1) - 3 ^ k := by rw [Nat.add_mul, one_mul]
        _ = 3 ^ k * 3 ^ k := by
          rw [show 3 ^ k - 1 + 1 = 3 ^ k by omega, Nat.mul_add, Nat.mul_one]
          omega
    rw [hnEven, Nat.mul_comm 2 k, pow_mul, pow_two] at heq
    omega
  have four_dvd (d : ℕ) (hd : d ∣ 2 ^ m) (hlarge : 2 < d) : 4 ∣ d := by
    obtain ⟨e, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have he : 2 ≤ e := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 1 by omega)
      norm_num at hle
      omega
    exact (show 2 ^ 2 ∣ 2 ^ e from pow_dvd_pow 2 he)
  have hleft : 4 ∣ 3 ^ k - 1 := four_dvd _ ⟨3 ^ k + 1, hfactor.symm⟩ (by omega)
  have hright : 4 ∣ 3 ^ k + 1 := four_dvd _
    ⟨3 ^ k - 1, by rw [Nat.mul_comm]; exact hfactor.symm⟩ (by omega)
  omega

end OeisA80101

#print axioms OeisA80101.twoPow_threePow_not_close
