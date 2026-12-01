import Mathlib
import FormalConjectures.GreensOpenProblems.«75»

/-!
# Affine invariance and deletion bounds for imbalance

An invertible affine map leaves the absolute side-count difference of a line unchanged.
Deleting points changes that difference by at most the number of deleted points.
-/

namespace ImbalanceMap

open Green75

/-- The affine map with translation `p` and columns `u` and `v`. -/
def affine (p u v : ℝ × ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + u.1 * z.1 + v.1 * z.2, p.2 + u.2 * z.1 + v.2 * z.2)

theorem affine_injective (p u v : ℝ × ℝ) (hdet : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    Function.Injective (affine p u v) := by
  intro x y h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp [affine] at h₁ h₂
  have hx : (u.1 * v.2 - u.2 * v.1) * (x.1 - y.1) = 0 := by
    linear_combination v.2 * h₁ - v.1 * h₂
  have hy : (u.1 * v.2 - u.2 * v.1) * (x.2 - y.2) = 0 := by
    linear_combination u.1 * h₂ - u.2 * h₁
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet))

theorem cross_affine (p u v a b x : ℝ × ℝ) :
    cross (affine p u v a) (affine p u v b) (affine p u v x) =
      (u.1 * v.2 - u.2 * v.1) * cross a b x := by
  unfold cross affine
  dsimp only
  ring

private theorem card_filter_image {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (hf : Function.Injective f)
    (P : β → Prop) (Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ x, P (f x) ↔ Q x) :
    ((S.image f).filter P).card = (S.filter Q).card := by
  have himage : (S.image f).filter P = (S.filter Q).image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, (h x).mp hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hQ⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (h x).mpr hQ⟩
  rw [himage, Finset.card_image_of_injective _ hf]

/-- An invertible affine map preserves imbalance even when it reverses orientation. -/
theorem imbalance_image_affine (p u v : ℝ × ℝ) (hdet : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (S : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) :
    imbalance (S.image (affine p u v)) (affine p u v a) (affine p u v b) =
      imbalance S a b := by
  classical
  have hinj := affine_injective p u v hdet
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · have hleft : leftCount (S.image (affine p u v)) (affine p u v a) (affine p u v b) =
        rightCount S a b :=
      card_filter_image S _ hinj _ _ (fun x => by
        rw [cross_affine, mul_pos_iff]
        simp [hneg, not_lt_of_ge hneg.le])
    have hright : rightCount (S.image (affine p u v)) (affine p u v a) (affine p u v b) =
        leftCount S a b :=
      card_filter_image S _ hinj _ _ (fun x => by
        rw [cross_affine, mul_neg_iff]
        simp [hneg, not_lt_of_ge hneg.le])
    rw [imbalance, imbalance, hleft, hright, abs_sub_comm]
  · have hleft : leftCount (S.image (affine p u v)) (affine p u v a) (affine p u v b) =
        leftCount S a b :=
      card_filter_image S _ hinj _ _ (fun x => by
        rw [cross_affine, mul_pos_iff]
        simp [hpos, not_lt_of_ge hpos.le])
    have hright : rightCount (S.image (affine p u v)) (affine p u v a) (affine p u v b) =
        rightCount S a b :=
      card_filter_image S _ hinj _ _ (fun x => by
        rw [cross_affine, mul_neg_iff]
        simp [hpos, not_lt_of_ge hpos.le])
    simp only [imbalance, hleft, hright]

private theorem filter_card_bounds {α : Type*} [DecidableEq α]
    {X Y : Finset α} (hYX : Y ⊆ X) (P : α → Prop) [DecidablePred P] :
    (Y.filter P).card ≤ (X.filter P).card ∧
      (X.filter P).card ≤ (Y.filter P).card + (X \ Y).card := by
  have hsub : Y.filter P ⊆ X.filter P := by
    intro x hx
    obtain ⟨hy, hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hYX hy, hp⟩
  have hdiff : X.filter P \ Y.filter P ⊆ X \ Y := by
    intro x hx
    obtain ⟨hxp, hnyp⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hxp
    exact Finset.mem_sdiff.mpr ⟨hx, fun hy => hnyp (Finset.mem_filter.mpr ⟨hy, hp⟩)⟩
  refine ⟨Finset.card_le_card hsub, ?_⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hbound := Finset.card_le_card hdiff
  omega

/-- Adding the points of `X \ Y` can raise imbalance by at most their number. -/
theorem imbalance_le_imbalance_add_card_sdiff {X Y : Finset (ℝ × ℝ)} (hYX : Y ⊆ X)
    (a b : ℝ × ℝ) :
    imbalance X a b ≤ imbalance Y a b + ((X \ Y).card : ℤ) := by
  classical
  have ⟨hl₁, hl₂⟩ := filter_card_bounds hYX (fun x => 0 < cross a b x)
  have ⟨hr₁, hr₂⟩ := filter_card_bounds hYX (fun x => cross a b x < 0)
  change leftCount Y a b ≤ leftCount X a b at hl₁
  change leftCount X a b ≤ leftCount Y a b + (X \ Y).card at hl₂
  change rightCount Y a b ≤ rightCount X a b at hr₁
  change rightCount X a b ≤ rightCount Y a b + (X \ Y).card at hr₂
  rw [imbalance, imbalance]
  apply abs_le.mpr
  have hUpper := le_abs_self ((leftCount Y a b : ℤ) - rightCount Y a b)
  have hLower := neg_le_abs ((leftCount Y a b : ℤ) - rightCount Y a b)
  constructor <;> omega

end ImbalanceMap

#print axioms ImbalanceMap.affine_injective
#print axioms ImbalanceMap.cross_affine
#print axioms ImbalanceMap.imbalance_image_affine
#print axioms ImbalanceMap.imbalance_le_imbalance_add_card_sdiff
