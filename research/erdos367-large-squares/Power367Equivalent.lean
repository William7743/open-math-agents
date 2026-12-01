import Power367Reduction

/-!
# Equivalence of the consecutive power bound and the two reduced conditions
-/

namespace OMA.R_Erdos367_erdos_367_parts_i_R2_H2_R1

private theorem one_le_square_full_part (m : ℕ) : 1 ≤ Erdos367.B 2 m := by
  unfold Erdos367.B
  apply Finset.one_le_prod'
  intro p hp
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hpPrime.ne_zero)

/-- The two reduced conditions together are equivalent to the original power bound. -/
theorem equivalent : OMA.R_Erdos367_erdos_367_parts_i_R2.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro horiginal
    constructor
    · intro k hk r hr
      obtain ⟨N, hN⟩ := horiginal k hk r hr
      refine ⟨N, fun n hn s hs _ ↦ ?_⟩
      have hprod : (∏ m ∈ s, Erdos367.B 2 m) ≤
          ∏ m ∈ Finset.Ico n (n + k), Erdos367.B 2 m :=
        Finset.prod_le_prod_of_subset_of_one_le' hs fun m _ _ ↦ one_le_square_full_part m
      exact (pow_le_pow_left₀ (Nat.zero_le _) hprod r).trans (hN n hn)
    · intro k hk r hr
      obtain ⟨N, hN⟩ := horiginal k hk r hr
      exact ⟨N, fun n hn _ ↦ hN n hn⟩
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂

end OMA.R_Erdos367_erdos_367_parts_i_R2_H2_R1
