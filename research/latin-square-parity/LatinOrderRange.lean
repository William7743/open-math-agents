import Latin26Prefix

namespace Latin26Prefix

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem residue_113 : residue 113 = 29 := by decide +kernel

/-- The two orders where the three-step criterion gives no certificate below 120. -/
theorem orders_below_120 (n : ℕ) (hpos : 0 < n) (hlt : n < 120) (he : Even n)
    (hl : ¬ (n - 1).Prime) (hr : ¬ (n + 1).Prime) :
    n = 94 ∨ n = 118 ∨ ∃ p : ℕ, n = p + 3 ∧ 5 ≤ p ∧ p.Prime ∧ residue p ≠ 5 := by
  by_cases hsmall : n < 94
  · exact Or.inr (Or.inr (prime_residue n hpos hsmall he hl hr))
  have hlo : 94 ≤ n := by omega
  have hmod := Nat.even_iff.mp he
  have hc : n = 94 ∨ n = 116 ∨ n = 118 := by
    interval_cases n <;> norm_num at *
  rcases hc with h | h | h
  · exact Or.inl h
  · subst n
    exact Or.inr (Or.inr ⟨113, rfl, by decide, by decide, by rw [residue_113]; decide⟩)
  · exact Or.inr (Or.inl h)

/-- An unbounded family outside all of the adjacent-prime, gap-three and gap-five cases. -/
theorem four_composite_neighbors (k : ℕ) :
    let n := 120 + 2310 * k
    Even n ∧ ¬ (n - 1).Prime ∧ ¬ (n + 1).Prime ∧ ¬ (n - 3).Prime ∧ ¬ (n - 5).Prime := by
  dsimp
  refine ⟨⟨60 + 1155 * k, by omega⟩, ?_, ?_, ?_, ?_⟩
  · apply Nat.not_prime_of_dvd_of_lt (m := 7) _ (by decide) (by omega)
    exact ⟨17 + 330 * k, by omega⟩
  · apply Nat.not_prime_of_dvd_of_lt (m := 11) _ (by decide) (by omega)
    exact ⟨11 + 210 * k, by omega⟩
  · apply Nat.not_prime_of_dvd_of_lt (m := 3) _ (by decide) (by omega)
    exact ⟨39 + 770 * k, by omega⟩
  · apply Nat.not_prime_of_dvd_of_lt (m := 5) _ (by decide) (by omega)
    exact ⟨23 + 462 * k, by omega⟩

end Latin26Prefix

#print axioms Latin26Prefix.orders_below_120
#print axioms Latin26Prefix.four_composite_neighbors
