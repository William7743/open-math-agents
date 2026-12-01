import FormalConjectures.ErdosProblems.«367»
import Power367Count
import Power367Square

/-! # Counting windows with a large product of powerful parts -/

namespace Power367Window

open Finset Filter

def block (k n : ℕ) : ℕ := ∏ m ∈ Ico n (n+k), Erdos367.B 2 m

/-- A large block contains a multiple of a large square. -/
theorem square_in_block {k n D : ℕ} (hn : 0 < n) (h : (D^3)^k < block k n) :
    ∃ m ∈ Ico n (n+k), ∃ d : ℕ, D < d ∧ d^2 ∣ m := by
  by_contra! hall
  apply (not_le_of_gt h)
  calc
    block k n ≤ ∏ _m ∈ Ico n (n+k), D^3 := by
      apply prod_le_prod'
      intro m hm
      obtain ⟨d, _, hd, hb⟩ := Power367Square.witness m (hn.trans_le (mem_Ico.mp hm).1)
      have hle : d ≤ D := by
        by_contra! hgt
        exact hall m hm d hgt hd
      exact hb.trans (Nat.pow_le_pow_left hle _)
    _ = (D^3)^k := by simp

/-- Uniform finite bound on the exceptional starts in any window of starting points. -/
theorem tail {L U D : ℕ} (k : ℕ) (hL : 0 < L) (hD : 0 < D) :
    ((Ico L U).filter (fun n => (D^3)^k < block k n)).card * D ≤ k * (U+k) := by
  classical
  let S := (Icc 1 (U+k)).filter (fun m => ∃ d : ℕ, D < d ∧ d^2 ∣ m)
  let starts (m : ℕ) := (range k).image (fun j => m-j)
  have hsub : (Ico L U).filter (fun n => (D^3)^k < block k n) ⊆ S.biUnion starts := by
    intro n hn
    obtain ⟨hn', hb⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hn'
    obtain ⟨m, hm, d, hd, hdiv⟩ := square_in_block (hL.trans_le hlo) hb
    obtain ⟨hmlo, hmhi⟩ := mem_Ico.mp hm
    apply mem_biUnion.mpr
    refine ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, d, hd, hdiv⟩, ?_⟩
    exact mem_image.mpr ⟨m-n, mem_range.mpr (by omega), by omega⟩
  have hc : (S.biUnion starts).card ≤ S.card * k := by
    calc
      _ ≤ ∑ m ∈ S, (starts m).card := card_biUnion_le
      _ ≤ ∑ _m ∈ S, k := by
        apply sum_le_sum
        exact fun m _ => card_image_le.trans (by simp)
      _ = _ := by simp
  calc
    _ ≤ (S.card * k) * D := Nat.mul_le_mul_right D ((card_le_card hsub).trans hc)
    _ = k * (S.card * D) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left k (Power367Count.large_square_count (U+k) D hD)

/-- For every threshold tending to infinity the exceptional starts have density zero.
The factor q formulation uses only natural-number counts. -/
theorem density_zero (k : ℕ) (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) (q : ℕ) :
    ∃ N : ℕ, ∀ X ≥ N, q * ((Ico 1 X).filter (fun n => f n < block k n)).card ≤ X := by
  let D := 4*(q+1)*(k+1)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp hf) ((D^3)^k)
  let L := max 1 M
  have hL : 0 < L := Nat.zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max (2*q*L) k, fun X hX => ?_⟩
  have hkX := (le_max_right (2*q*L) k).trans hX
  have hLX := (le_max_left (2*q*L) k).trans hX
  let late := (Ico L X).filter (fun n => (D^3)^k < block k n)
  have hsub : (Ico 1 X).filter (fun n => f n < block k n) ⊆ range L ∪ late := by
    intro n hn
    obtain ⟨h, hb⟩ := mem_filter.mp hn
    by_cases hl : n < L
    · exact mem_union_left _ (mem_range.mpr hl)
    · have hln : L ≤ n := Nat.le_of_not_gt hl
      exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hln, (mem_Ico.mp h).2⟩,
        lt_of_le_of_lt (hM n ((le_max_right 1 M).trans hln)) hb⟩)
  have hcard : ((Ico 1 X).filter (fun n => f n < block k n)).card ≤ L + late.card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (by simp))
  have ht : late.card * D ≤ k*(X+k) := tail k hL hD
  have hlate : 2*q*late.card ≤ X := by
    refine Nat.le_of_mul_le_mul_right (c := 2*(k+1)) ?_ (by positivity)
    -- Cancel a positive common factor after applying the square-divisor estimate.
    calc
      _ ≤ late.card * D := by dsimp [D]; nlinarith [Nat.zero_le (late.card*k)]
      _ ≤ k*(X+k) := ht
      _ ≤ X*(2*(k+1)) := by nlinarith [Nat.mul_le_mul_left k hkX]
  calc
    _ ≤ q*(L+late.card) := Nat.mul_le_mul_left _ hcard
    _ ≤ X := by rw [Nat.mul_add]; rw [Nat.mul_assoc] at hLX hlate; omega

end Power367Window

#print axioms Power367Window.density_zero
