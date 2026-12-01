import Mathlib

/-! Incidence rows for a basis of the first n squares. -/
namespace GreenRows
open Finset
open scoped Pointwise

def clipped (n : ℕ) (A : Finset ℕ) := A.filter (· ≤ n^2)
def row (B : Finset ℕ) (x : ℕ) := B.filter fun y => IsSquare (x+y)

/-- Clipping at the largest square preserves every required sum. -/
theorem covered_rows (n : ℕ) (A : Finset ℕ)
    (h : (Icc 1 n).image (·^2) ⊆ A + A) :
    n ≤ ∑ x ∈ clipped n A, (row (clipped n A) x).card := by
  let B := clipped n A
  have hcov : (Icc 1 n).image (·^2) ⊆
      B.biUnion (fun x => (row B x).image (x+·)) := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_add.mp (h (mem_image.mpr ⟨i,hi,rfl⟩))
    have hle := Nat.pow_le_pow_left (mem_Icc.mp hi).2 2
    have hx' : x ∈ B := mem_filter.mpr ⟨hx,by omega⟩
    have hy' : y ∈ B := mem_filter.mpr ⟨hy,by omega⟩
    exact mem_biUnion.mpr ⟨x,hx',mem_image.mpr ⟨y,mem_filter.mpr ⟨hy',i,by rw [hxy,pow_two]⟩,hxy⟩⟩
  have hcard : ((Icc 1 n).image (·^2)).card = n := by
    rw [card_image_of_injective _ (by
      intro a b he
      change a^2 = b^2 at he
      nlinarith [Nat.pow_left_injective (by decide : 2 ≠ 0) he] : Function.Injective (fun a : ℕ => a^2))]
    simp
  calc
    n = _ := hcard.symm
    _ ≤ _ := card_le_card hcov
    _ ≤ _ := card_biUnion_le
    _ ≤ _ := sum_le_sum fun x _ => card_image_le

end GreenRows
#print axioms GreenRows.covered_rows