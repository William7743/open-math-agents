import Density24
import ResiduePerm

namespace A352148
open OMA.S_oeis_a352148

/-- For every positive shift and width, odd cores passing the triangular digit
test occupy at most `2^(w-1)` residue classes modulo `10^w`. -/
theorem odd_shift_residue_cover {k w : ℕ} (hk : 1 ≤ k) (hw : 1 ≤ w) :
    ∃ S : Finset ℕ, S.card ≤ 2 ^ (w - 1) ∧ (∀ n ∈ S, n < 10 ^ w) ∧
      ∀ h : ℕ, h % 2 = 1 → P (h * 10 ^ k) → h % 10 ^ w ∈ S := by
  apply odd_shift_residue_cover_of_injOn hk hw
  intro x hx y hy hxy
  have hx' : x < 10 ^ w := hx
  have hy' : y < 10 ^ w := hy
  have h := (shifted_quadratic_modEq hk w x y).1 hxy
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] using h

#print axioms odd_shift_residue_cover

end A352148
