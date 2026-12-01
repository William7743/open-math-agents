import LegendreMass

open scoped BigOperators
open Filter LegendreMass

namespace LegendreDensity

private theorem block_proportion {N : ℕ} {c C : ℝ} (hN : 2 ≤ N) (hc : 0 < c)
    (hC : 0 < C)
    (hmass : c * (N : ℝ) ^ 2 / Real.log N ≤ ∑ k ∈ Finset.Ico N (4 * N), (occ k : ℝ))
    (hupper : ∀ k ∈ Finset.Ico N (4 * N), (occ k : ℝ) ≤ C * k / Real.log k) :
    c / (8 * C) * (N : ℝ) ≤
      ((Finset.Ico N (4 * N)).filter (fun k => c / 6 * (N : ℝ) / Real.log N ≤
        (occ k : ℝ))).card := by
  classical
  let x : ℝ := N
  let s := Finset.Ico N (4 * N)
  let t := c / 6 * x / Real.log x
  let rich := s.filter (fun k => t ≤ (occ k : ℝ))
  let poor := s.filter (fun k => ¬ t ≤ (occ k : ℝ))
  let B := 4 * C * x / Real.log x
  have hx : 1 < x := by
    change (1 : ℝ) < (N : ℝ)
    exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log x := Real.log_pos hx
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpoint : ∀ k ∈ s, (occ k : ℝ) ≤ B := by
    intro k hk
    have ⟨hklo, hkhi⟩ := Finset.mem_Ico.mp hk
    have hklo' : x ≤ (k : ℝ) := by
      change (N : ℝ) ≤ (k : ℝ)
      exact_mod_cast hklo
    have hkhi' : (k : ℝ) ≤ 4 * x := by
      change (k : ℝ) ≤ 4 * (N : ℝ)
      exact_mod_cast hkhi.le
    have hlogk : Real.log x ≤ Real.log k := Real.log_le_log (by linarith) hklo'
    calc
      (occ k : ℝ) ≤ C * k / Real.log k := hupper k hk
      _ ≤ C * k / Real.log x :=
        div_le_div_of_nonneg_left (by positivity) hlog hlogk
      _ ≤ B := by
        apply (div_le_div_iff_of_pos_right hlog).mpr
        calc
          C * k ≤ C * (4 * x) := mul_le_mul_of_nonneg_left hkhi' hC.le
          _ = 4 * C * x := by ring
  have hcard : (s.card : ℝ) = 3 * x := by
    have heq : s.card = 3 * N := by dsimp [s]; rw [Nat.card_Ico]; omega
    change (s.card : ℝ) = 3 * (N : ℝ)
    exact_mod_cast heq
  have hsplit : (∑ k ∈ s, (occ k : ℝ)) =
      (∑ k ∈ rich, (occ k : ℝ)) + ∑ k ∈ poor, (occ k : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not s (fun k => t ≤ (occ k : ℝ))
      (fun k => (occ k : ℝ))).symm
  have hrich : (∑ k ∈ rich, (occ k : ℝ)) ≤ (rich.card : ℝ) * B := by
    calc
      _ ≤ ∑ _k ∈ rich, B :=
        Finset.sum_le_sum fun k hk => hpoint k (Finset.mem_filter.mp hk).1
      _ = _ := by simp [nsmul_eq_mul]
  have hpoor : (∑ k ∈ poor, (occ k : ℝ)) ≤ c / 2 * x ^ 2 / Real.log x := by
    calc
      _ ≤ ∑ _k ∈ poor, t := Finset.sum_le_sum fun _k hk =>
        (lt_of_not_ge (Finset.mem_filter.mp hk).2).le
      _ = (poor.card : ℝ) * t := by simp [nsmul_eq_mul]
      _ ≤ (s.card : ℝ) * t := by
        apply mul_le_mul_of_nonneg_right _ ht
        exact_mod_cast (Finset.card_filter_le _ _)
      _ = _ := by rw [hcard]; dsimp [t]; ring
  have hcount : c / 2 * x ^ 2 / Real.log x ≤ (rich.card : ℝ) * B := by
    change c * x ^ 2 / Real.log x ≤ ∑ k ∈ s, (occ k : ℝ) at hmass
    rw [hsplit] at hmass
    calc
      c / 2 * x ^ 2 / Real.log x =
          c * x ^ 2 / Real.log x - c / 2 * x ^ 2 / Real.log x := by ring
      _ ≤ _ := (sub_le_iff_le_add).mpr (hmass.trans (add_le_add hrich hpoor))
  have hcancel : c / 2 * x ≤ (rich.card : ℝ) * (4 * C) := by
    apply le_of_mul_le_mul_right _ (show 0 < x / Real.log x by positivity)
    calc
      c / 2 * x * (x / Real.log x) = c / 2 * x ^ 2 / Real.log x := by ring
      _ ≤ (rich.card : ℝ) * B := hcount
      _ = (rich.card : ℝ) * (4 * C) * (x / Real.log x) := by dsimp only [B]; ring
  change c / (8 * C) * x ≤ (rich.card : ℝ)
  calc
    c / (8 * C) * x = c * x / (8 * C) := by ring
    _ ≤ (rich.card : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- The block mass lower bound and the individual upper bound give an explicit count of
blocks meeting the threshold `(c / 6) * N / log N`. -/
theorem positive_proportion_explicit {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hmass : ∀ᶠ N : ℕ in atTop,
      c * (N : ℝ) ^ 2 / Real.log N ≤ ∑ k ∈ Finset.Ico N (4 * N), (occ k : ℝ))
    (hupper : ∀ᶠ k : ℕ in atTop, (occ k : ℝ) ≤ C * k / Real.log k) :
    ∀ᶠ N : ℕ in atTop, c / (8 * C) * (N : ℝ) ≤ ((Finset.Ico N (4 * N)).filter
      (fun k => c / 6 * (N : ℝ) / Real.log N ≤ (occ k : ℝ))).card := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hupper
  filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_ge_atTop K, hmass] with N hN hNK hNmass
  exact block_proportion hN hc hC hNmass fun k hk =>
    hK k (hNK.trans (Finset.mem_Ico.mp hk).1)

/-- An eventual upper bound on individual square-block counts upgrades the mass bound
to a positive proportion of blocks whose counts are at least a constant times `N / log N`. -/
theorem positive_proportion
    (hupper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, (occ k : ℝ) ≤ C * k / Real.log k) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
      δ * (N : ℝ) ≤ ((Finset.Ico N (4 * N)).filter
        (fun k => η * (N : ℝ) / Real.log N ≤ (occ k : ℝ))).card := by
  obtain ⟨c, hc, hmass⟩ := LegendreMass.large_block_primes
  obtain ⟨C, hC, hbound⟩ := hupper
  exact ⟨c / (8 * C), by positivity, c / 6, by positivity,
    positive_proportion_explicit hc hC hmass hbound⟩

#print axioms positive_proportion_explicit
#print axioms positive_proportion

end LegendreDensity
