import GreenRows
import GreenCommon
import GreenWedge
import GreenTau

/-! An explicit divisor-counting estimate for bases of the first n squares. -/
namespace GreenEstimate
open Finset
open scoped Pointwise

theorem finite_bound (n T : ℕ) (A : Finset ℕ)
    (hcover : (Icc 1 n).image (·^2) ⊆ A+A)
    (hτ : ∀ d : ℕ, 0 < d → d ≤ n^2 → d.divisors.card ≤ T) :
    n^2 ≤ A.card^3*(1+T) := by
  classical
  let B := GreenRows.clipped n A
  let S := GreenRows.row B
  have hsub (x : ℕ) : S x ⊆ B := filter_subset _ _
  have hpair (y z : ℕ) (hz : z ∈ B) (hlt : y < z) :
      (B.filter fun x => y ∈ S x ∧ z ∈ S x).card ≤ T := by
    have hcl : z ≤ n^2 := (mem_filter.mp hz).2
    calc
      _ ≤ (B.filter fun x => IsSquare (x+y) ∧ IsSquare (x+z)).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hxb,hy,hz'⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hxb,(mem_filter.mp hy).2,(mem_filter.mp hz').2⟩
      _ ≤ (z-y).divisors.card := GreenCommon.card_square_shifts_le_divisors B hlt
      _ ≤ T := hτ _ (by omega) (by omega)
  have hcodeg (y : ℕ) (hy : y ∈ B) (z : ℕ) (hz : z ∈ B) (hne : y ≠ z) :
      (B.filter fun x => y ∈ S x ∧ z ∈ S x).card ≤ T := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hpair y z hz h
    · simpa only [and_comm] using hpair z y hy h
  have hwed := GreenWedge.edge_count_sq_le B S T (fun x _ => hsub x) hcodeg
  let E := ∑ x ∈ B, (S x).card
  have hlo : n ≤ E := GreenRows.covered_rows n A hcover
  have hhi : E ≤ B.card^2 := calc
    _ ≤ ∑ _x ∈ B, B.card := sum_le_sum fun x _ => card_le_card (hsub x)
    _ = _ := by simp [pow_two]
  have hBA : B.card ≤ A.card := card_le_card (filter_subset _ _)
  calc
    n^2 ≤ E^2 := Nat.pow_le_pow_left hlo _
    _ ≤ B.card*E+B.card^3*T := hwed
    _ ≤ B.card*B.card^2+B.card^3*T := by gcongr
    _ = B.card^3*(1+T) := by ring
    _ ≤ _ := by gcongr

theorem real_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 0 < n → ∀ A : Finset ℕ,
      (Icc 1 n).image (·^2) ⊆ A+A →
        (n:ℝ)^2 ≤ 3*C*(A.card:ℝ)^3*(n:ℝ)^(2*δ) := by
  obtain ⟨C,hC,hτ⟩ := GreenTau.exists_divisors_card_le_rpow δ hδ
  refine ⟨C,hC,?_⟩
  intro n hn A hc
  let R := C*(n:ℝ)^(2*δ)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hn1 (by positivity))
  have he := finite_bound n ⌊R⌋₊ A hc (fun d hd hdn => Nat.le_floor <| calc
    _ ≤ C*(d:ℝ)^δ := hτ d hd
    _ ≤ C*((n:ℝ)^2)^δ := by gcongr; exact_mod_cast hdn
    _ = R := by rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ n)]; norm_num [R])
  have hn' : (n:ℝ)^2 ≤ (A.card:ℝ)^3*(1+(⌊R⌋₊:ℝ)) := by exact_mod_cast he
  have hfl := Nat.floor_le (show 0 ≤ R by linarith)
  calc
    _ ≤ _ := hn'
    _ ≤ (A.card:ℝ)^3*(3*R) := by gcongr; linarith
    _ = _ := by dsimp [R]; ring
end GreenEstimate
#print axioms GreenEstimate.real_bound