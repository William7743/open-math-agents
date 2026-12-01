import LegendreMass

open Filter
open scoped ArithmeticFunction BigOperators

namespace Oppermann

private theorem prime_weight_lower {N : ℕ} (hN : 2 ≤ N) (s : Finset ℕ)
    (hs : ∀ p ∈ s, N ≤ p) :
    ((s.filter Nat.Prime).card : ℝ) * Real.log (N : ℝ) ≤ ∑ p ∈ s, Λ p := by
  calc
    _ = ∑ _p ∈ s.filter Nat.Prime, Real.log (N : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ s.filter Nat.Prime, Λ p := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp', hprime⟩ := Finset.mem_filter.mp hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime hprime]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hs p hp')
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private theorem square_mass_le_halves {N k : ℕ} (hN : 2 ≤ N) (hk : N ≤ k) :
    (LegendreMass.occ k : ℝ) * Real.log (N : ℝ) ≤
      (∑ p ∈ Finset.Ioo (k ^ 2) (k * (k + 1)), Λ p) +
      (∑ p ∈ Finset.Ioo ((k + 1) * k) ((k + 1) ^ 2), Λ p) := by
  let lo := Finset.Ioo (k ^ 2) (k * (k + 1))
  let hi := Finset.Ioo ((k + 1) * k) ((k + 1) ^ 2)
  have hksq : k ≤ k ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right k (by omega)
  have hmul : k * (k + 1) = (k + 1) * k := Nat.mul_comm _ _
  have hnot : ¬ (k * (k + 1)).Prime := by
    rw [Nat.prime_mul_iff]
    omega
  have hdis : Disjoint (lo.filter Nat.Prime) (hi.filter Nat.Prime) := by
    refine Finset.disjoint_left.mpr fun p hp hp' => ?_
    have h1 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp).1).2
    have h2 := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hp').1).1
    omega
  have hsplit : ((Finset.Ioo (k ^ 2) ((k + 1) ^ 2)).filter Nat.Prime) =
      lo.filter Nat.Prime ∪ hi.filter Nat.Prime := by
    have hmid1 : k ^ 2 ≤ k * (k + 1) := by
      rw [pow_two]
      exact Nat.mul_le_mul_left k (by omega)
    have hmid2 : (k + 1) * k ≤ (k + 1) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left (k + 1) (by omega)
    ext p
    simp only [lo, hi, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_union]
    constructor
    · rintro ⟨⟨hl, hu⟩, hp⟩
      rcases lt_trichotomy p (k * (k + 1)) with hlt | heq | hgt
      · exact Or.inl ⟨⟨hl, hlt⟩, hp⟩
      · exact (hnot (heq ▸ hp)).elim
      · exact Or.inr ⟨⟨hmul ▸ hgt, hu⟩, hp⟩
    · rintro (⟨⟨hl, hu⟩, hp⟩ | ⟨⟨hl, hu⟩, hp⟩)
      · exact ⟨⟨hl, hu.trans_le (hmul.symm ▸ hmid2)⟩, hp⟩
      · exact ⟨⟨(hmul ▸ hmid1).trans_lt hl, hu⟩, hp⟩
  have hlo := prime_weight_lower hN lo
    (fun p hp => hk.trans (hksq.trans (Finset.mem_Ioo.mp hp).1.le))
  have hhi := prime_weight_lower hN hi (fun p hp =>
    hk.trans (hksq.trans (by
      have hb := (Finset.mem_Ioo.mp hp).1
      rw [pow_two]
      nlinarith)))
  change _ ≤ (∑ p ∈ lo, Λ p) + ∑ p ∈ hi, Λ p
  unfold LegendreMass.occ
  rw [hsplit, Finset.card_union_of_disjoint hdis, Nat.cast_add, add_mul]
  exact add_le_add hlo hhi

/-- A square interval with many primes forces linear mass at one of its bounding centers. -/
theorem linear_total_mass_or_succ {k : ℕ} (hk : 2 ≤ k) {d : ℝ} (hd : 0 ≤ d)
    (hocc : d * (k : ℝ) / Real.log (k : ℝ) ≤ (LegendreMass.occ k : ℝ)) :
    (d / 4 * (k : ℝ) ≤ (∑ p ∈ Finset.Ioo (k * (k - 1)) (k ^ 2), Λ p) +
      (∑ p ∈ Finset.Ioo (k ^ 2) (k * (k + 1)), Λ p)) ∨
    (d / 4 * ((k + 1 : ℕ) : ℝ) ≤ (∑ p ∈ Finset.Ioo ((k + 1) * (k + 1 - 1)) ((k + 1) ^ 2), Λ p) +
      (∑ p ∈ Finset.Ioo ((k + 1) ^ 2) ((k + 1) * (k + 1 + 1)), Λ p)) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  let A := ∑ p ∈ Finset.Ioo (k ^ 2) (k * (k + 1)), Λ p
  let B := ∑ p ∈ Finset.Ioo ((k + 1) * k) ((k + 1) ^ 2), Λ p
  have hsum : d * (k : ℝ) ≤ A + B :=
    ((div_le_iff₀ hlog).mp hocc).trans (square_mass_le_halves hk le_rfl)
  by_cases hA : d / 2 * (k : ℝ) ≤ A
  · left
    have hn : 0 ≤ ∑ p ∈ Finset.Ioo (k * (k - 1)) (k ^ 2), Λ p :=
      Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hbound : d / 4 * (k : ℝ) ≤ d / 2 * (k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact hbound.trans (hA.trans (le_add_of_nonneg_left hn))
  · right
    rw [Nat.add_sub_cancel]
    have hB : d / 2 * (k : ℝ) ≤ B := by linarith
    have hn : 0 ≤ ∑ p ∈ Finset.Ioo ((k + 1) ^ 2) ((k + 1) * (k + 1 + 1)), Λ p :=
      Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hbound : d / 4 * ((k + 1 : ℕ) : ℝ) ≤ d / 2 * (k : ℝ) := by
      push_cast
      nlinarith [mul_nonneg hd (show 0 ≤ (k : ℝ) - 1 by linarith)]
    exact hbound.trans (hB.trans (le_add_of_nonneg_right hn))

/-- Every sufficiently large block of centers from `N` through `4N` contains a center
whose two open half-windows have combined von Mangoldt mass at least a constant times its center. -/
theorem eventually_block_linear_total_mass :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∃ x : ℕ, N ≤ x ∧ x ≤ 4 * N ∧
      c * (x : ℝ) ≤ (∑ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), Λ p) +
        (∑ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), Λ p) := by
  let d := Real.log 2 / 2
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d / 24, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ), LegendreMass.large_block_primes_explicit]
    with N hN hm
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hcard : (Finset.Ico N (4 * N)).card = 3 * N := by
    rw [Nat.card_Ico]
    omega
  have hex : ∃ k ∈ Finset.Ico N (4 * N),
      d / 3 * (N : ℝ) / Real.log (N : ℝ) ≤ (LegendreMass.occ k : ℝ) := by
    by_contra! hn
    have hne : (Finset.Ico N (4 * N)).Nonempty :=
      ⟨N, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hlt : (∑ k ∈ Finset.Ico N (4 * N), (LegendreMass.occ k : ℝ)) <
        ∑ _k ∈ Finset.Ico N (4 * N), (d / 3 * (N : ℝ) / Real.log (N : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne hn
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_mul, Nat.cast_ofNat] at hlt
    have heq : 3 * (N : ℝ) * (d / 3 * (N : ℝ) / Real.log (N : ℝ)) =
        d * (N : ℝ) ^ 2 / Real.log (N : ℝ) := by ring
    rw [heq] at hlt
    exact (not_lt_of_ge hm) hlt
  obtain ⟨k, hk, hocc⟩ := hex
  obtain ⟨hNk, hkN⟩ := Finset.mem_Ico.mp hk
  let A := ∑ p ∈ Finset.Ioo (k ^ 2) (k * (k + 1)), Λ p
  let B := ∑ p ∈ Finset.Ioo ((k + 1) * k) ((k + 1) ^ 2), Λ p
  have hsum : d / 3 * (N : ℝ) ≤ A + B :=
    ((div_le_iff₀ hlog).mp hocc).trans (square_mass_le_halves hN hNk)
  have hbound (x : ℕ) (hx : x ≤ 4 * N) : d / 24 * (x : ℝ) ≤ d / 6 * (N : ℝ) := by
    have hx' : (x : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hx
    nlinarith [mul_le_mul_of_nonneg_left hx' hd.le]
  by_cases hA : d / 6 * (N : ℝ) ≤ A
  · refine ⟨k, hNk, hkN.le, ?_⟩
    have hn : 0 ≤ ∑ p ∈ Finset.Ioo (k * (k - 1)) (k ^ 2), Λ p :=
      Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    exact (hbound k hkN.le).trans (hA.trans (le_add_of_nonneg_left hn))
  · have hB : d / 6 * (N : ℝ) ≤ B := by linarith
    have hk1 : k + 1 ≤ 4 * N := by omega
    refine ⟨k + 1, by omega, hk1, ?_⟩
    rw [Nat.add_sub_cancel]
    have hn : 0 ≤ ∑ p ∈ Finset.Ioo ((k + 1) ^ 2) ((k + 1) * (k + 1 + 1)), Λ p :=
      Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    exact (hbound (k + 1) hk1).trans (hB.trans (le_add_of_nonneg_right hn))

/-- The combined open half-window mass is at least linear for arbitrarily large centers. -/
theorem frequently_linear_total_mass :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ x : ℕ in atTop,
      c * (x : ℝ) ≤ (∑ p ∈ Finset.Ioo (x * (x - 1)) (x ^ 2), Λ p) +
        (∑ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), Λ p) := by
  obtain ⟨c, hc, h⟩ := eventually_block_linear_total_mass
  obtain ⟨M, hM⟩ := eventually_atTop.mp h
  refine ⟨c, hc, frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨x, hx, _, hm⟩ := hM (max N M) (le_max_right _ _)
  exact ⟨x, (le_max_left _ _).trans hx, hm⟩

end Oppermann

#print axioms Oppermann.linear_total_mass_or_succ
#print axioms Oppermann.eventually_block_linear_total_mass
#print axioms Oppermann.frequently_linear_total_mass
