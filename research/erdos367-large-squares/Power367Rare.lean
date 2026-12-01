import Power367Count
import FormalConjecturesForMathlib.Data.Set.Density

set_option autoImplicit false

/-! # Density of windows containing large square divisors -/

namespace Power367Rare

open Finset Filter Classical

/-- The window at `n` contains an entry divisible by the square of an integer above `D`. -/
def hasLargeSquare (k D n : ℕ) : Prop :=
  ∃ m ∈ Ico n (n + k), ∃ d : ℕ, D < d ∧ d ^ 2 ∣ m

/-- An entry has a square divisor whose root raised to the fixed power exceeds the start. -/
def singleLargeSquare (k a n : ℕ) : Prop :=
  ∃ m ∈ Ico n (n + k), ∃ d : ℕ, d ^ 2 ∣ m ∧ n < d ^ a

/-- The square-divisor condition appearing in the H2 premise. -/
def fourLargeSquares (k r n : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Ico n (n + k) ∧ 4 ≤ s.card ∧
    ∀ m ∈ s, ∃ d : ℕ, d ^ 2 ∣ m ∧ n < d ^ (6 * k * r)

/-- Each integer with a large square divisor lies in at most `k` windows. -/
theorem tail {L X D : ℕ} (k : ℕ) (hL : 0 < L) (hD : 0 < D) :
    ((Ico L X).filter (hasLargeSquare k D)).card * D ≤ k * (X + k) := by
  classical
  let S := (Icc 1 (X + k)).filter (fun m => ∃ d : ℕ, D < d ∧ d ^ 2 ∣ m)
  let starts (m : ℕ) := (range k).image (fun j => m - j)
  have hsub : (Ico L X).filter (hasLargeSquare k D) ⊆ S.biUnion starts := by
    intro n hn
    obtain ⟨hn', m, hm, d, hd, hdiv⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn'
    obtain ⟨hmlo, hmhi⟩ := mem_Ico.mp hm
    apply mem_biUnion.mpr
    refine ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, d, hd, hdiv⟩, ?_⟩
    exact mem_image.mpr ⟨m - n, mem_range.mpr (by omega), by omega⟩
  have hc : (S.biUnion starts).card ≤ S.card * k := calc
    _ ≤ ∑ m ∈ S, (starts m).card := card_biUnion_le
    _ ≤ ∑ _m ∈ S, k := by
      apply sum_le_sum
      exact fun _ _ => card_image_le.trans (by simp)
    _ = _ := by simp
  calc
    _ ≤ (S.card * k) * D := Nat.mul_le_mul_right D ((card_le_card hsub).trans hc)
    _ = k * (S.card * D) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left k (Power367Count.large_square_count (X + k) D hD)

/-- A predicate that eventually forces a square divisor above every fixed threshold
has natural density zero, expressed with natural-number counts. -/
theorem density_zero_of_eventually_large (k : ℕ) (P : ℕ → Prop)
    (hP : ∀ D : ℕ, 0 < D → ∃ L : ℕ, ∀ n ≥ L, P n → hasLargeSquare k D n)
    (q : ℕ) : ∃ N : ℕ, ∀ X ≥ N, q * ((Ico 1 X).filter P).card ≤ X := by
  classical
  let D := 4 * (q + 1) * (k + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨M, hM⟩ := hP D hD
  let L := max 1 M
  have hL : 0 < L := Nat.zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max (2 * q * L) k, fun X hX => ?_⟩
  have hkX := (le_max_right (2 * q * L) k).trans hX
  have hLX := (le_max_left (2 * q * L) k).trans hX
  let late := (Ico L X).filter (hasLargeSquare k D)
  have hsub : (Ico 1 X).filter P ⊆ range L ∪ late := by
    intro n hn
    obtain ⟨h, hnP⟩ := mem_filter.mp hn
    by_cases hl : n < L
    · exact mem_union_left _ (mem_range.mpr hl)
    · have hln : L ≤ n := Nat.le_of_not_gt hl
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hln, (mem_Ico.mp h).2⟩,
        hM n ((le_max_right 1 M).trans hln) hnP⟩)
  have hcard : ((Ico 1 X).filter P).card ≤ L + late.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))
  have ht : late.card * D ≤ k * (X + k) := tail k hL hD
  have hlate : 2 * q * late.card ≤ X := by
    refine Nat.le_of_mul_le_mul_right (c := 2 * (k + 1)) ?_ (by positivity)
    calc
      _ ≤ late.card * D := by dsimp [D]; nlinarith [Nat.zero_le (late.card * k)]
      _ ≤ k * (X + k) := ht
      _ ≤ X * (2 * (k + 1)) := by nlinarith [Nat.mul_le_mul_left k hkX]
  calc
    _ ≤ q * (L + late.card) := Nat.mul_le_mul_left _ hcard
    _ ≤ X := by rw [Nat.mul_add]; rw [Nat.mul_assoc] at hLX hlate; omega

theorem single_square_density_zero (k a q : ℕ) :
    ∃ N : ℕ, ∀ X ≥ N,
      q * ((Ico 1 X).filter (singleLargeSquare k a)).card ≤ X := by
  refine density_zero_of_eventually_large k (singleLargeSquare k a) ?_ q
  intro D _
  refine ⟨D ^ a, ?_⟩
  rintro n hn ⟨m, hm, d, hdiv, hpow⟩
  refine ⟨m, hm, d, ?_, hdiv⟩
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_left h a).trans hn)) hpow

/-- The set of starts satisfying the H2 premise has density zero for each fixed `k, r`. -/
theorem h2_density_zero (k r q : ℕ) :
    ∃ N : ℕ, ∀ X ≥ N, q * ((Ico 1 X).filter (fourLargeSquares k r)).card ≤ X := by
  obtain ⟨N, hN⟩ := single_square_density_zero k (6 * k * r) q
  refine ⟨N, fun X hX => (Nat.mul_le_mul_left q (card_le_card ?_)).trans (hN X hX)⟩
  intro n hn
  obtain ⟨hnX, s, hs, hcard, hs'⟩ := mem_filter.mp hn
  obtain ⟨m, hm⟩ := card_pos.mp (by omega : 0 < s.card)
  exact mem_filter.mpr ⟨hnX, m, hs hm, hs' m hm⟩

/-- The usual real-valued density limit for the H2 premise. -/
theorem h2_density_tendsto_zero (k r : ℕ) :
    Tendsto (fun X : ℕ => ((((Ico 1 X).filter (fourLargeSquares k r)).card : ℕ) : ℝ) / X)
      atTop (nhds (0 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
  have hqpos : 0 < (q : ℝ) := (by positivity : 0 < 1 / ε).trans hq
  have hε' : 1 / (q : ℝ) < ε := (div_lt_iff₀ hqpos).2 (by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).1 hq)
  obtain ⟨N, hN⟩ := h2_density_zero k r q
  refine ⟨max N 1, fun X hX => ?_⟩
  have hXpos : 0 < X := (by decide : 0 < 1).trans_le ((le_max_right N 1).trans hX)
  have hbound := hN X ((le_max_left N 1).trans hX)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine (div_le_div_iff₀ (by exact_mod_cast hXpos) hqpos).2 ?_ |>.trans_lt hε'
  have hbound' : (q : ℝ) * ((Ico 1 X).filter (fourLargeSquares k r)).card ≤ X := by
    exact_mod_cast hbound
  simpa only [mul_one, mul_comm] using hbound'

/-- The H2 premise has natural density zero in the sense of `Set.HasDensity`. -/
theorem h2_hasDensity_zero (k r : ℕ) : {n : ℕ | fourLargeSquares k r n}.HasDensity 0 := by
  unfold Set.HasDensity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
  have hqpos : 0 < (q : ℝ) := (by positivity : 0 < 1 / ε).trans hq
  have hε' : 1 / (q : ℝ) < ε := (div_lt_iff₀ hqpos).2 (by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).1 hq)
  obtain ⟨N, hN⟩ := h2_density_zero k r (2 * q)
  refine ⟨max N (2 * q + 1), fun X hX => ?_⟩
  have hXpos : 0 < X := by have := (le_max_right N (2 * q + 1)).trans hX; omega
  have hbound := hN X ((le_max_left N (2 * q + 1)).trans hX)
  let full := (range X).filter (fourLargeSquares k r)
  have hset : (full : Set ℕ) = {n | fourLargeSquares k r n} ∩ Set.Iio X := by
    ext n
    simp [full, and_comm]
  have hsub : full ⊆ {0} ∪ (Ico 1 X).filter (fourLargeSquares k r) := by
    intro n hn
    obtain ⟨hnX, hnP⟩ := mem_filter.mp hn
    by_cases h0 : n = 0
    · exact mem_union_left _ (mem_singleton.mpr h0)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, mem_range.mp hnX⟩, hnP⟩)
  have hcount : full.card ≤ 1 + ((Ico 1 X).filter (fourLargeSquares k r)).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))
  have htotal : q * full.card ≤ X := by
    have h := Nat.mul_le_mul_left q hcount
    have hqX := (le_max_right N (2 * q + 1)).trans hX
    rw [Nat.mul_add, Nat.mul_one] at h
    rw [Nat.mul_assoc] at hbound
    omega
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, ← hset, Set.ncard_coe_finset,
    Nat.ncard_Iio, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ full.card / X)]
  refine (div_le_div_iff₀ (by exact_mod_cast hXpos) hqpos).2 ?_ |>.trans_lt hε'
  have htotal' : (q : ℝ) * full.card ≤ X := by exact_mod_cast htotal
  simpa only [mul_one, mul_comm] using htotal'

end Power367Rare

#print axioms Power367Rare.tail
#print axioms Power367Rare.single_square_density_zero
#print axioms Power367Rare.h2_density_zero
#print axioms Power367Rare.h2_density_tendsto_zero
#print axioms Power367Rare.h2_hasDensity_zero
