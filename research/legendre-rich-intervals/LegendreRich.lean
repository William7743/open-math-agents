import LegendreDensity
import LegendreSieve

open Filter LegendreMass

namespace LegendreRich

/-- A positive proportion of the blocks in `[N, 4N)` have prime counts of order
at least `N / log N`. -/
theorem rich_blocks :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ N : ℕ in atTop,
      δ * (N : ℝ) ≤ ((Finset.Ico N (4 * N)).filter
        (fun k => η * (N : ℝ) / Real.log N ≤ (occ k : ℝ))).card :=
  LegendreDensity.positive_proportion LegendreSieve.square_upper

private theorem lower_density_of_rich {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hblocks : ∀ᶠ N : ℕ in atTop,
      δ * (N : ℝ) ≤ ((Finset.Ico N (4 * N)).filter
        (fun k => η * (N : ℝ) / Real.log N ≤ (occ k : ℝ))).card) :
    ∀ᶠ X : ℕ in atTop,
      δ / 5 * (X : ℝ) ≤ ((Finset.Ico (2 : ℕ) X).filter
        (fun k : ℕ => η / 4 * (k : ℝ) / Real.log k ≤ (occ k : ℝ))).card := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hblocks
  filter_upwards [eventually_ge_atTop (4 * K), eventually_ge_atTop (20 : ℕ)] with X hXK hX
  let N := X / 4
  have hNK : K ≤ N := by dsimp [N]; omega
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hfour : 4 * N ≤ X := by dsimp [N]; omega
  have hfive : X ≤ 5 * N := by dsimp [N]; omega
  have hNreal : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlogN : 0 < Real.log N := Real.log_pos hNreal
  let s := (Finset.Ico N (4 * N)).filter (fun k => η * (N : ℝ) / Real.log N ≤ (occ k : ℝ))
  let t := (Finset.Ico (2 : ℕ) X).filter (fun k : ℕ => η / 4 * (k : ℝ) / Real.log k ≤ (occ k : ℝ))
  have hsubset : s ⊆ t := by
    intro k hk
    obtain ⟨hI, hcount⟩ := Finset.mem_filter.mp hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hI
    have hlo' : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlo
    have hhi' : (k : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hhi.le
    have hlogk : Real.log N ≤ Real.log k := Real.log_le_log (by linarith) hlo'
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hN.trans hlo, hhi.trans_le hfour⟩, ?_⟩
    calc
      η / 4 * (k : ℝ) / Real.log k ≤ η / 4 * (k : ℝ) / Real.log N :=
        div_le_div_of_nonneg_left (by positivity) hlogN hlogk
      _ ≤ η * (N : ℝ) / Real.log N := by
        apply (div_le_div_iff_of_pos_right hlogN).mpr
        calc
          η / 4 * (k : ℝ) ≤ η / 4 * (4 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hhi' (by positivity)
          _ = η * (N : ℝ) := by ring
      _ ≤ (occ k : ℝ) := hcount
  change δ / 5 * (X : ℝ) ≤ (t.card : ℝ)
  calc
    δ / 5 * (X : ℝ) ≤ δ / 5 * (5 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hfive) (by positivity)
    _ = δ * (N : ℝ) := by ring
    _ ≤ (s.card : ℝ) := hK N hNK
    _ ≤ (t.card : ℝ) := by exact_mod_cast Finset.card_le_card hsubset

/-- The blocks containing at least `η * k / log k` primes have positive lower density. -/
theorem lower_density :
    ∃ δ : ℝ, 0 < δ ∧ ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
      δ * (X : ℝ) ≤ ((Finset.Ico (2 : ℕ) X).filter
        (fun k : ℕ => η * (k : ℝ) / Real.log k ≤ (occ k : ℝ))).card := by
  obtain ⟨δ, hδ, η, hη, hblocks⟩ := rich_blocks
  exact ⟨δ / 5, by positivity, η / 4, by positivity, lower_density_of_rich hδ hη hblocks⟩

/-- An explicit density bound for blocks with at least `(log 2 / 48) * k / log k` primes. -/
theorem lower_density_explicit :
    ∀ᶠ X : ℕ in atTop, (Real.log 2 / 23040) * (X : ℝ) ≤
      ((Finset.Ico (2 : ℕ) X).filter (fun k : ℕ =>
        (Real.log 2 / 48) * (k : ℝ) / Real.log k ≤ (occ k : ℝ))).card := by
  have hc : 0 < Real.log 2 / 2 := by positivity
  have hblocks := LegendreDensity.positive_proportion_explicit hc
    (by norm_num : 0 < (288 : ℝ)) LegendreMass.large_block_primes_explicit
    LegendreSieve.square_upper_explicit
  have h := lower_density_of_rich (δ := (Real.log 2 / 2) / (8 * 288))
    (η := (Real.log 2 / 2) / 6) (by positivity) (by positivity) hblocks
  simpa only [show (Real.log 2 / 2) / (8 * 288) / 5 = Real.log 2 / 23040 by ring,
    show (Real.log 2 / 2) / 6 / 4 = Real.log 2 / 48 by ring] using h

#print axioms rich_blocks
#print axioms lower_density
#print axioms lower_density_explicit

end LegendreRich
