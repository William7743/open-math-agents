import Mathlib

namespace AngleMedian

private theorem exists_adjacent_of_right_heavy {α : Type*} (weight : α → ℕ)
    (K left : ℕ) (a : α) (tail : List α)
    (hstart : left + K < (tail.map weight).sum)
    (hgap : ∀ pre b post, a :: tail = pre ++ b :: post →
      (K : ℤ) < |((post.map weight).sum : ℤ) - (left + (pre.map weight).sum : ℕ)|) :
    ∃ pre b c post, a :: tail = pre ++ b :: c :: post ∧
      2 * (K + 1) ≤ weight b + weight c := by
  induction tail generalizing left a with
  | nil =>
    simp at hstart
  | cons b rest ih =>
    have hnext := hgap [a] b rest rfl
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hnext
    simp only [List.map_cons, List.sum_cons] at hstart
    rcases lt_abs.mp hnext with hright | hleft
    · have hstart' : left + weight a + K < (rest.map weight).sum := by omega
      have hgap' : ∀ pre c post, b :: rest = pre ++ c :: post →
          (K : ℤ) < |((post.map weight).sum : ℤ) -
            (left + weight a + (pre.map weight).sum : ℕ)| := by
        intro pre c post heq
        simpa only [List.map_cons, List.sum_cons, Nat.add_assoc] using
          hgap (a :: pre) c post (congrArg (List.cons a) heq)
      obtain ⟨pre, c, d, post, heq, hweight⟩ :=
        ih (left + weight a) b hstart' hgap'
      exact ⟨a :: pre, c, d, post, congrArg (List.cons a) heq, hweight⟩
    · exact ⟨[], a, b, rest, rfl, by omega⟩

/-- If every group has left and right totals differing by more than `K`,
some adjacent pair of groups has combined weight at least `2 * (K + 1)`. -/
theorem exists_adjacent_add_ge {α : Type*} (weight : α → ℕ) (groups : List α)
    (K : ℕ) (hne : groups ≠ [])
    (hgap : ∀ pre a post, groups = pre ++ a :: post →
      (K : ℤ) < |((post.map weight).sum : ℤ) - ((pre.map weight).sum : ℤ)|) :
    ∃ pre a b post, groups = pre ++ a :: b :: post ∧
      2 * (K + 1) ≤ weight a + weight b := by
  cases groups with
  | nil => exact (hne rfl).elim
  | cons a tail =>
    have hhead := hgap [] a tail rfl
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero, sub_zero,
      abs_of_nonneg (Int.natCast_nonneg _)] at hhead
    exact exists_adjacent_of_right_heavy weight K 0 a tail (by omega) (by simpa using hgap)

end AngleMedian

#print axioms AngleMedian.exists_adjacent_add_ge
