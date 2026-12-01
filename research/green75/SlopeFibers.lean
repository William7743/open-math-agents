import FormalConjectures.GreensOpenProblems.«75»
import AngleMedian

/-! Slope fibers at a point whose first coordinate is strictly smallest. -/

namespace SlopeFibers

open Green75

/-- The slope of the line from `p` to `x` when their first coordinates differ. -/
noncomputable def slope (p x : ℝ × ℝ) : ℝ := (x.2 - p.2) / (x.1 - p.1)

private theorem cross_eq_slope_mul {p q x : ℝ × ℝ} (hq : p.1 < q.1) (hx : p.1 < x.1) :
    cross p q x = (slope p x - slope p q) * ((q.1 - p.1) * (x.1 - p.1)) := by
  unfold cross slope
  field_simp [ne_of_gt (sub_pos.mpr hq), ne_of_gt (sub_pos.mpr hx)]

private theorem slope_fiber_sum (Y : Finset (ℝ × ℝ)) (p : ℝ × ℝ) (l : List ℝ)
    (hl : l.Nodup) (P : ℝ × ℝ → Prop) [DecidablePred P]
    (hmem : ∀ x ∈ Y, slope p x ∈ l ↔ P x) :
    (l.map (fun a => (Y.filter fun x => slope p x = a).card)).sum = (Y.filter P).card := by
  rw [← List.sum_toFinset _ hl, Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  exact Finset.filter_congr (fun x hx => by simpa only [List.mem_toFinset] using hmem x hx)

private theorem filter_erase_eq (X : Finset (ℝ × ℝ)) (p : ℝ × ℝ)
    (P : ℝ × ℝ → Prop) [DecidablePred P] (hp : ¬ P p) :
    (X.erase p).filter P = X.filter P := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun he => hp (he ▸ h.2), h.1⟩, h.2⟩⟩

/-- If every line through the leftmost point `p` and another member of `X` has imbalance
greater than `K`, two distinct slopes from `p` carry at least `2 * (K + 1)` points in total. -/
theorem exists_large_fibers (X : Finset (ℝ × ℝ)) (p : ℝ × ℝ) (K : ℕ)
    (hp : p ∈ X) (hcard : 2 ≤ X.card) (hfirst : ∀ x ∈ X.erase p, p.1 < x.1)
    (hgap : ∀ q ∈ X.erase p, (K : ℤ) < Green75.imbalance X p q) :
    ∃ a b : ℝ, a < b ∧ a ∈ (X.erase p).image (slope p) ∧ b ∈ (X.erase p).image (slope p) ∧
      2 * (K + 1) ≤ ((X.erase p).filter fun x => slope p x = a).card +
        ((X.erase p).filter fun x => slope p x = b).card := by
  classical
  let Y := X.erase p
  let S := Y.image (slope p)
  let groups := S.sort
  let weight (a : ℝ) := (Y.filter fun x => slope p x = a).card
  have hY : Y.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (X.erase p).card
    rw [Finset.card_erase_of_mem hp]
    omega
  have hsorted : groups.Pairwise (· < ·) := S.sortedLT_sort.pairwise
  have hmem {a : ℝ} : a ∈ groups ↔ a ∈ S := Finset.mem_sort _
  have hne : groups ≠ [] := by
    obtain ⟨x, hx⟩ := hY
    have hxg : slope p x ∈ groups := hmem.mpr (Finset.mem_image_of_mem _ hx)
    intro he
    simp [he] at hxg
  have hdifference (pre : List ℝ) (a : ℝ) (post : List ℝ)
      (hcut : groups = pre ++ a :: post) :
      (K : ℤ) < |((post.map weight).sum : ℤ) - ((pre.map weight).sum : ℤ)| := by
    have hsplit := List.pairwise_append.mp (hcut ▸ hsorted)
    have hpre {b : ℝ} (hb : b ∈ pre) : b < a :=
      hsplit.2.2 b hb a (List.mem_cons_self ..)
    have hpost {b : ℝ} (hb : b ∈ post) : a < b :=
      (List.pairwise_cons.mp hsplit.2.1).1 b hb
    have hag : a ∈ groups := by simp [hcut]
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hmem.mp hag)
    have hpreMem (x : ℝ × ℝ) (hx : x ∈ Y) : slope p x ∈ pre ↔ slope p x < slope p q := by
      refine ⟨hpre, fun hlt => ?_⟩
      have hxg := hmem.mpr (Finset.mem_image_of_mem (slope p) hx)
      simp only [hcut, List.mem_append, List.mem_cons] at hxg
      rcases hxg with hb | he | hb
      · exact hb
      · exact (lt_irrefl _ (he ▸ hlt)).elim
      · exact ((not_lt_of_ge (hpost hb).le) hlt).elim
    have hpostMem (x : ℝ × ℝ) (hx : x ∈ Y) : slope p x ∈ post ↔ slope p q < slope p x := by
      refine ⟨hpost, fun hlt => ?_⟩
      have hxg := hmem.mpr (Finset.mem_image_of_mem (slope p) hx)
      simp only [hcut, List.mem_append, List.mem_cons] at hxg
      rcases hxg with hb | he | hb
      · exact ((not_lt_of_ge (hpre hb).le) hlt).elim
      · exact (lt_irrefl _ (he ▸ hlt)).elim
      · exact hb
    have hslopeSign (x : ℝ × ℝ) (hx : x ∈ Y) :=
      cross_eq_slope_mul (hfirst q hq) (hfirst x hx)
    have hscalePos (x : ℝ × ℝ) (hx : x ∈ Y) :
        0 < (q.1 - p.1) * (x.1 - p.1) :=
      mul_pos (sub_pos.mpr (hfirst q hq)) (sub_pos.mpr (hfirst x hx))
    have hleft : (post.map weight).sum = leftCount X p q := by
      unfold leftCount
      rw [← filter_erase_eq X p (fun x => 0 < cross p q x) (by simp [cross_self_left])]
      apply slope_fiber_sum Y p post (hsplit.2.1.sublist (List.sublist_cons_self ..)).nodup
      intro x hx
      rw [hpostMem x hx, hslopeSign x hx, mul_pos_iff_of_pos_right (hscalePos x hx), sub_pos]
    have hright : (pre.map weight).sum = rightCount X p q := by
      unfold rightCount
      rw [← filter_erase_eq X p (fun x => cross p q x < 0) (by simp [cross_self_left])]
      apply slope_fiber_sum Y p pre hsplit.1.nodup
      intro x hx
      rw [hpreMem x hx, hslopeSign x hx, ← sub_neg]
      refine ⟨fun h => mul_neg_of_neg_of_pos h (hscalePos x hx), fun h => ?_⟩
      exact lt_of_not_ge (fun hnonneg =>
        (not_lt_of_ge (mul_nonneg hnonneg (hscalePos x hx).le)) h)
    rw [hleft, hright]
    exact hgap q hq
  obtain ⟨pre, a, b, post, hcut, hab⟩ :=
    AngleMedian.exists_adjacent_add_ge weight groups K hne hdifference
  have htail := (List.pairwise_append.mp (hcut ▸ hsorted)).2.1
  exact ⟨a, b, (List.pairwise_cons.mp htail).1 b (List.mem_cons_self ..),
    hmem.mp (by simp [hcut]), hmem.mp (by simp [hcut]), hab⟩

end SlopeFibers

#print axioms SlopeFibers.exists_large_fibers
