import Certificate20Part00
import Certificate20Part01
import Certificate20Part02
import Certificate20Part03
import Certificate20Part04
import Certificate20Part05
import Certificate20Part06
import Certificate20Part07
import Certificate20Part08
import Certificate20Part09
import Certificate20Part10
import Certificate20Part11
import Certificate20Part12

namespace Certificate20

private theorem combined : Band 0 25000 :=
  joinBands part00 (joinBands part01 (joinBands part02 (joinBands part03 (joinBands part04 (joinBands part05 (joinBands part06 (joinBands part07 (joinBands part08 (joinBands part09 (joinBands part10 (joinBands part11 (part12))))))))))))

/-- Every even index in this finite interval has a positive split with
    the required prime quadruplet. -/
theorem even_split_five (n : ℕ) (lo : 50000 < n) (hi : n ≤ 100000) (even : Even n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      ∃ t : ℕ, 3 * x.totient + y.totient = 30*t+12 ∧
        (30*t+11).Prime ∧ (30*t+13).Prime ∧ (30*t+17).Prime ∧ (30*t+19).Prime ∧
        30*t+12 ∈ ([34842, 55332, 67212, 69492, 79692] : List ℕ) := by
  obtain ⟨k, hk⟩ := even
  have hidx := combined (k - 25001) (by omega) (by omega)
  have hEq : 50002 + 2*(k-25001) = n := by omega
  rw [hEq] at hidx
  exact hidx

/-- The same certificate with the finite list of centers omitted. -/
theorem even_split (n : ℕ) (lo : 50000 < n) (hi : n ≤ 100000) (even : Even n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      ∃ t : ℕ, 3 * x.totient + y.totient = 30*t+12 ∧
        (30*t+11).Prime ∧ (30*t+13).Prime ∧ (30*t+17).Prime ∧ (30*t+19).Prime := by
  obtain ⟨x, y, hx, hy, hsum, t, ht, h₁, h₂, h₃, h₄, _⟩ :=
    even_split_five n lo hi even
  exact ⟨x, y, hx, hy, hsum, t, ht, h₁, h₂, h₃, h₄⟩

end Certificate20
