import Mathlib

/-! Exact passage from the odd square labels to a two-set basis for triangular numbers. -/
namespace GreenTriangle
open Finset
open scoped Pointwise

def triangle (i : ℕ) := i*(i+1)/2

def OddCover (n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ n → Odd i → i^2 ∈ A+A

def TriCover (n : ℕ) (B C : Finset ℕ) : Prop :=
  ∀ i : ℕ, 2*i+1 ≤ n → triangle i ∈ B+C

private theorem triangle_identity (i : ℕ) : (2*i+1)^2 = 8*triangle i+1 := by
  have h : 2 ∣ i*(i+1) := by
    rcases Nat.even_or_odd i with ⟨k,h⟩ | ⟨k,h⟩
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  have he := Nat.mul_div_cancel' h
  unfold triangle
  nlinarith

/-- Project even summands by flooring at scale 8, and odd summands by adding
6 before flooring. The residue of an odd square makes the carry exact. -/
theorem project (n : ℕ) (A : Finset ℕ) (hA : OddCover n A) :
    ∃ B C : Finset ℕ, B.card+C.card ≤ A.card ∧ TriCover n B C := by
  let E := A.filter (fun a => a%2=0)
  let O := A.filter (fun a => ¬ a%2=0)
  let B := E.image (fun a => a/8)
  let C := O.image (fun a => (a+6)/8)
  have orient (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hex : x%2=0)
      (hoy : y%2≠0) (k : ℕ) (hxy : x+y=8*k+1) : k ∈ B+C := by
    refine mem_add.mpr ⟨x/8,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hex⟩,rfl⟩,
      (y+6)/8,mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hoy⟩,rfl⟩,?_⟩
    omega
  refine ⟨B,C,?_,?_⟩
  · calc
      _ ≤ E.card+O.card := Nat.add_le_add card_image_le card_image_le
      _ = _ := card_filter_add_card_filter_not ..
  · intro i hi
    obtain ⟨x,hx,y,hy,hs⟩ := mem_add.mp (hA (2*i+1) (by omega) hi ⟨i,rfl⟩)
    rw [triangle_identity] at hs
    by_cases hex : x%2=0
    · exact orient x y hx hy hex (by omega) _ hs
    · exact orient y x hy hx (by omega) hex _ (by omega)

/-- Lift the two colors to residues 0 and 1 modulo 8. -/
theorem embed (n : ℕ) (B C : Finset ℕ) (hc : TriCover n B C) :
    ∃ A : Finset ℕ, A.card ≤ B.card+C.card ∧ OddCover n A := by
  let E := B.image (fun b => 8*b)
  let O := C.image (fun c => 8*c+1)
  refine ⟨E ∪ O,(card_union_le E O).trans (Nat.add_le_add card_image_le card_image_le),?_⟩
  rintro _ _ hi ⟨i,rfl⟩
  obtain ⟨b,hb,c,hc',he⟩ := mem_add.mp (hc i hi)
  refine mem_add.mpr ⟨8*b,mem_union_left _ (mem_image.mpr ⟨b,hb,rfl⟩),
    8*c+1,mem_union_right _ (mem_image.mpr ⟨c,hc',rfl⟩),?_⟩
  rw [triangle_identity,← he]; ring

theorem budget_iff (n m : ℕ) :
    (∃ A : Finset ℕ, A.card ≤ m ∧ OddCover n A) ↔
    ∃ B C : Finset ℕ, B.card+C.card ≤ m ∧ TriCover n B C := by
  constructor
  · rintro ⟨A,hcard,hA⟩
    obtain ⟨B,C,hle,h⟩ := project n A hA
    exact ⟨B,C,hle.trans hcard,h⟩
  · rintro ⟨B,C,hcard,h⟩
    obtain ⟨A,hle,hA⟩ := embed n B C h
    exact ⟨A,hle.trans hcard,hA⟩

end GreenTriangle
#print axioms GreenTriangle.budget_iff