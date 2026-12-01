import FormalConjectures.GreensOpenProblems.«75»
import Mathlib

/-! Median lines for finite unions of the two positive coordinate axes. -/

namespace Green75

def horizontalAxisEmbedding : ℝ ↪ ℝ × ℝ :=
  ⟨fun x => (x, 0), fun _ _ h => congrArg Prod.fst h⟩

def verticalAxisEmbedding : ℝ ↪ ℝ × ℝ :=
  ⟨fun y => (0, y), fun _ _ h => congrArg Prod.snd h⟩

private theorem orderStatisticCounts (S : Finset ℝ) (i : Fin S.card) :
    ∃ s ∈ S, (S.filter (· < s)).card = i.val ∧
      (S.filter (s < ·)).card = S.card - 1 - i.val := by
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  refine ⟨e i, Finset.orderEmbOfFin_mem S rfl i, ?_, ?_⟩
  · conv_lhs =>
      enter [1, 2]
      rw [← Finset.map_orderEmbOfFin_univ S rfl]
    rw [Finset.filter_map, Finset.card_map, ← Fin.card_Iio i]
    congr 1
    ext j
    simp [e, Finset.mem_Iio]
  · conv_lhs =>
      enter [1, 2]
      rw [← Finset.map_orderEmbOfFin_univ S rfl]
    rw [Finset.filter_map, Finset.card_map, ← Fin.card_Ioi i]
    congr 1
    ext j
    simp [e, Finset.mem_Ioi]

private theorem disjoint_axis_maps (S T : Finset ℝ) (hS : ∀ x ∈ S, 0 < x) :
    Disjoint (S.map horizontalAxisEmbedding) (T.map verticalAxisEmbedding) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨y, _, hxy⟩ := Finset.mem_map.mp hq
  have hzero : 0 = x := congrArg Prod.fst hxy
  exact (ne_of_gt (hS x hx)) hzero.symm

private theorem axis_leftCount (S T : Finset ℝ) (hS : ∀ x ∈ S, 0 < x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    leftCount (S.map horizontalAxisEmbedding ∪ T.map verticalAxisEmbedding) (s, 0) (0, t) =
      (S.filter (· < s)).card + (T.filter (· < t)).card := by
  unfold leftCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    ((disjoint_axis_maps S T hS).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
  congr 1
  · apply congrArg Finset.card
    ext x
    have hcross : cross (s, 0) (0, t) (x, 0) = t * (s - x) := by
      unfold cross
      ring
    simp only [Finset.mem_filter]
    change (x ∈ S ∧ 0 < cross (s, 0) (0, t) (x, 0)) ↔ _
    rw [hcross, mul_pos_iff_of_pos_left ht, sub_pos]
  · apply congrArg Finset.card
    ext y
    have hcross : cross (s, 0) (0, t) (0, y) = s * (t - y) := by
      unfold cross
      ring
    simp only [Finset.mem_filter]
    change (y ∈ T ∧ 0 < cross (s, 0) (0, t) (0, y)) ↔ _
    rw [hcross, mul_pos_iff_of_pos_left hs, sub_pos]

private theorem axis_rightCount (S T : Finset ℝ) (hS : ∀ x ∈ S, 0 < x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    rightCount (S.map horizontalAxisEmbedding ∪ T.map verticalAxisEmbedding) (s, 0) (0, t) =
      (S.filter (s < ·)).card + (T.filter (t < ·)).card := by
  unfold rightCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint
    ((disjoint_axis_maps S T hS).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [Finset.filter_map, Finset.filter_map, Finset.card_map, Finset.card_map]
  congr 1
  · apply congrArg Finset.card
    ext x
    have hcross : cross (s, 0) (0, t) (x, 0) = t * (s - x) := by
      unfold cross
      ring
    simp only [Finset.mem_filter]
    change (x ∈ S ∧ cross (s, 0) (0, t) (x, 0) < 0) ↔ _
    rw [hcross]
    exact and_congr_right fun _ => by
      constructor
      · intro hneg
        apply sub_neg.mp
        exact lt_of_not_ge fun hnonneg =>
          (not_le_of_gt hneg) (mul_nonneg ht.le hnonneg)
      · exact fun hlt => mul_neg_of_pos_of_neg ht (sub_neg.mpr hlt)
  · apply congrArg Finset.card
    ext y
    have hcross : cross (s, 0) (0, t) (0, y) = s * (t - y) := by
      unfold cross
      ring
    simp only [Finset.mem_filter]
    change (y ∈ T ∧ cross (s, 0) (0, t) (0, y) < 0) ↔ _
    rw [hcross]
    exact and_congr_right fun _ => by
      constructor
      · intro hneg
        apply sub_neg.mp
        exact lt_of_not_ge fun hnonneg =>
          (not_le_of_gt hneg) (mul_nonneg hs.le hnonneg)
      · exact fun hlt => mul_neg_of_pos_of_neg hs (sub_neg.mpr hlt)

/-- The lower median of the positive horizontal coordinates and the upper median of the
positive vertical coordinates determine a line of imbalance at most one. -/
theorem exists_median_line_two_positive_axes (S T : Finset ℝ) (hS₀ : S.Nonempty)
    (hT₀ : T.Nonempty) (hS : ∀ x ∈ S, 0 < x) (hT : ∀ y ∈ T, 0 < y) :
    ∃ s ∈ S, ∃ t ∈ T, (s, (0 : ℝ)) ≠ ((0 : ℝ), t) ∧
      imbalance (S.map horizontalAxisEmbedding ∪ T.map verticalAxisEmbedding) (s, 0) (0, t) ≤ 1 := by
  have hSc := Finset.card_pos.mpr hS₀
  have hTc := Finset.card_pos.mpr hT₀
  let i : Fin S.card := ⟨(S.card - 1) / 2, by omega⟩
  let j : Fin T.card := ⟨T.card / 2, by omega⟩
  obtain ⟨s, hs, hsl, hsr⟩ := orderStatisticCounts S i
  obtain ⟨t, ht, htl, htr⟩ := orderStatisticCounts T j
  refine ⟨s, hs, t, ht, ?_, ?_⟩
  · intro heq
    exact (ne_of_gt (hS s hs)) (congrArg Prod.fst heq)
  · unfold imbalance
    rw [axis_leftCount S T hS (hS s hs) (hT t ht),
      axis_rightCount S T hS (hS s hs) (hT t ht), hsl, hsr, htl, htr]
    dsimp [i, j]
    rw [abs_le]
    omega

#print axioms exists_median_line_two_positive_axes

end Green75
