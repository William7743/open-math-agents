import Mathlib

open scoped BigOperators

namespace Latin26Prefix

def residue (p : ℕ) : ZMod p :=
  4 * ∑ j ∈ Finset.range p, (j.factorial : ZMod p) * (6 : ZMod p)⁻¹ ^ j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem residue_table :
    residue 23 = 20 ∧ residue 31 = 10 ∧ residue 47 = 35 ∧ residue 53 = 19 ∧
      residue 61 = 46 ∧ residue 73 = 21 ∧ residue 83 = 65 ∧ residue 89 = 48 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem candidate_orders (n : ℕ) (hpos : 0 < n) (hlt : n < 94) (heven : Even n)
    (hl : ¬ (n - 1).Prime) (hr : ¬ (n + 1).Prime) :
    n = 26 ∨ n = 34 ∨ n = 50 ∨ n = 56 ∨ n = 64 ∨ n = 76 ∨ n = 86 ∨ n = 92 := by
  have hmod : n % 2 = 0 := Nat.even_iff.mp heven
  interval_cases n
  all_goals norm_num at hmod
  all_goals norm_num at hl
  all_goals norm_num at hr
  all_goals norm_num

theorem prime_residue (n : ℕ) (hpos : 0 < n) (hlt : n < 94) (heven : Even n)
    (hl : ¬ (n - 1).Prime) (hr : ¬ (n + 1).Prime) :
    ∃ p : ℕ, n = p + 3 ∧ 5 ≤ p ∧ p.Prime ∧ residue p ≠ 5 := by
  rcases residue_table with ⟨r23, r31, r47, r53, r61, r73, r83, r89⟩
  rcases candidate_orders n hpos hlt heven hl hr with h | h | h | h | h | h | h | h <;>
    subst n
  · exact ⟨23, by decide, by decide, by decide, by rw [r23]; decide⟩
  · exact ⟨31, by decide, by decide, by decide, by rw [r31]; decide⟩
  · exact ⟨47, by decide, by decide, by decide, by rw [r47]; decide⟩
  · exact ⟨53, by decide, by decide, by decide, by rw [r53]; decide⟩
  · exact ⟨61, by decide, by decide, by decide, by rw [r61]; decide⟩
  · exact ⟨73, by decide, by decide, by decide, by rw [r73]; decide⟩
  · exact ⟨83, by decide, by decide, by decide, by rw [r83]; decide⟩
  · exact ⟨89, by decide, by decide, by decide, by rw [r89]; decide⟩

/-- The next even order with neither adjacent number prime has no prime predecessor at gap 3. -/
theorem boundary_94 :
    Even (94 : ℕ) ∧ ¬ (94 - 1 : ℕ).Prime ∧ ¬ (94 + 1 : ℕ).Prime ∧
      ¬ ∃ p : ℕ, 94 = p + 3 ∧ p.Prime := by
  refine ⟨⟨47, by decide⟩, by decide, by decide, ?_⟩
  rintro ⟨p, hp, hprime⟩
  have hp' : p = 91 := by omega
  subst p
  exact (by decide : ¬ Nat.Prime 91) hprime

end Latin26Prefix

#print axioms Latin26Prefix.residue_table
#print axioms Latin26Prefix.candidate_orders
#print axioms Latin26Prefix.prime_residue
#print axioms Latin26Prefix.boundary_94
