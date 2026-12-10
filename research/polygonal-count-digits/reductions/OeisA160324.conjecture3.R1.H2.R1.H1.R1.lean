import OMAReductions.R_OeisA160324_conjecture3_R1_H2_R1

-- Credit: @William7743
/-! A count in a box of side L is at most L squared: once the two polygonal indices
are fixed, the nonnegative square index is unique. Choosing a larger radix makes the
product of three sparse integers a simultaneous exact certificate for every count
in the stable prefix. The first 128 multiplicities have separately checked witnesses
from the OEIS A165141 table. -/

namespace OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1

open Finset OeisA160324

/-- Dividing by a power of the base and reducing modulo the base extracts the
corresponding digit of a finite base-`b` expansion. -/
theorem sum_range_div_pow_mod {b N : ℕ} (hb : 2 ≤ b) (f : ℕ → ℕ)
    (hf : ∀ i < N, f i < b) {n : ℕ} (hn : n < N) :
    (∑ i ∈ Finset.range N, f i * b ^ i) / b ^ n % b = f n := by
  induction N generalizing f n with
  | zero => exact (Nat.not_lt_zero n hn).elim
  | succ N ih =>
    have hzero : f 0 < b := hf 0 (Nat.zero_lt_succ N)
    have hsum :
        (∑ i ∈ Finset.range (N + 1), f i * b ^ i) =
          (∑ i ∈ Finset.range N, f (i + 1) * b ^ i) * b + f 0 := by
      rw [Finset.sum_range_succ', Finset.sum_mul]
      simp only [pow_succ, mul_assoc, pow_zero, mul_one]
    cases n with
    | zero =>
      rw [hsum, pow_zero, Nat.div_one, Nat.mul_add_mod_of_lt hzero]
    | succ n =>
      have hbpos : 0 < b := Nat.lt_of_lt_of_le (by decide : 0 < 2) hb
      rw [hsum, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_comm _ (f 0),
        Nat.add_mul_div_right _ _ hbpos, Nat.div_eq_of_lt hzero, Nat.zero_add]
      exact ih (fun i => f (i + 1)) (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi))
        (Nat.succ_lt_succ_iff.mp hn)

/-- The number of ordered triples of indices below `L` whose exponents sum to `k`. -/
private def tripleCount (u v w : ℕ → ℕ) (L k : ℕ) : ℕ :=
  ∑ x ∈ range L, ∑ y ∈ range L, ∑ z ∈ range L,
    if u x + v y + w z = k then 1 else 0

/-- The product of the three sums of powers of `b` truncated at `L`. -/
private def packedProduct (u v w : ℕ → ℕ) (L b : ℕ) : ℕ :=
  (∑ x ∈ range L, b ^ u x) * (∑ y ∈ range L, b ^ v y) * (∑ z ∈ range L, b ^ w z)

/-- Group the contributions to the product by their total exponent. -/
theorem packedProduct_eq_sum (u v w : ℕ → ℕ) {L D b : ℕ}
    (hdeg : ∀ x < L, ∀ y < L, ∀ z < L, u x + v y + w z < D) :
    packedProduct u v w L b = ∑ k ∈ range D, tripleCount u v w L k * b ^ k := by
  calc
    packedProduct u v w L b = ∑ x ∈ range L, ∑ y ∈ range L, ∑ z ∈ range L,
        b ^ (u x + v y + w z) := by
      unfold packedProduct
      rw [Finset.sum_mul_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum, pow_add]
    _ = ∑ x ∈ range L, ∑ y ∈ range L, ∑ z ∈ range L, ∑ k ∈ range D,
        (if u x + v y + w z = k then 1 else 0) * b ^ k := by
      refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦
        Finset.sum_congr rfl fun z hz ↦ ?_
      have hmem := mem_range.mpr (hdeg x (mem_range.mp hx) y (mem_range.mp hy) z (mem_range.mp hz))
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, if_pos hmem]
    _ = ∑ k ∈ range D, tripleCount u v w L k * b ^ k := by
      unfold tripleCount
      simp_rw [Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      exact Finset.sum_comm

/-- If every coefficient is below the base, the packed product's digit is the triple count. -/
theorem packed_digit (u v w : ℕ → ℕ) {L D b n : ℕ}
    (hb : 2 ≤ b) (hn : n < D)
    (hdeg : ∀ x < L, ∀ y < L, ∀ z < L, u x + v y + w z < D)
    (hcount : ∀ k < D, tripleCount u v w L k < b) :
    packedProduct u v w L b / b ^ n % b = tripleCount u v w L n := by
  rw [packedProduct_eq_sum u v w hdeg]
  exact sum_range_div_pow_mod hb (tripleCount u v w L) hcount hn

/-- Global bounds on the triple counts suffice at every digit. -/
theorem packed_digit_of_count_lt (u v w : ℕ → ℕ) {L b n : ℕ}
    (hb : 2 ≤ b) (hcount : ∀ k, tripleCount u v w L k < b) :
    packedProduct u v w L b / b ^ n % b = tripleCount u v w L n := by
  let D := (∑ x ∈ range L, u x) + (∑ y ∈ range L, v y) + (∑ z ∈ range L, w z) + n + 1
  refine packed_digit u v w hb (D := D) (by dsimp [D]; omega) ?_ (fun k _ ↦ hcount k)
  intro x hx y hy z hz
  have hu : u x ≤ ∑ i ∈ range L, u i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (u i)) (mem_range.mpr hx)
  have hv : v y ≤ ∑ i ∈ range L, v i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (v i)) (mem_range.mpr hy)
  have hw : w z ≤ ∑ i ∈ range L, w i :=
    Finset.single_le_sum (fun i _ ↦ Nat.zero_le (w i)) (mem_range.mpr hz)
  dsimp [D]
  omega

private def weight (n x y z : ℕ) : ℕ :=
  if x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n then 1 else 0

/-- The sum in `OeisA160324.a` with a common parameter for the three ranges. -/
private def CountBox (L n : ℕ) : ℕ :=
  ∑ x ∈ Finset.range L, ∑ y ∈ Finset.range L, ∑ z ∈ Finset.range L, weight n x y z

private lemma pred_sq_le_polygonal {k x : ℕ} (hk : 4 ≤ k) :
    (x - 1) ^ 2 ≤ OeisA160324.polygonalNumber k x := by
  cases x with
  | zero => simp [OeisA160324.polygonalNumber]
  | succ j =>
    simp only [OeisA160324.polygonalNumber, Nat.succ_sub_one]
    have hround : (j + 1) * j ≤ 2 * (((j + 1) * j) / 2) + 1 := by omega
    have hexpand : (j + 1) * j = j ^ 2 + j := by ring
    have hscale : 2 * (((j + 1) * j) / 2) ≤ (k - 2) * (((j + 1) * j) / 2) :=
      Nat.mul_le_mul_right _ (by omega)
    change j ^ 2 ≤ (k - 2) * (((j + 1) * j) / 2) + (j + 1)
    omega

/-- Every representation already belongs to the ranges used in `OeisA160324.a`. -/
theorem representation_bounds {x y z n : ℕ}
    (h : x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n) :
    x < n.sqrt + 2 ∧ y < n.sqrt + 2 ∧ z < n.sqrt + 2 := by
  have hx : x ≤ n.sqrt := Nat.le_sqrt'.mpr (by omega)
  have hy : y - 1 ≤ n.sqrt := Nat.le_sqrt'.mpr
    (le_trans (pred_sq_le_polygonal (k := 5) (by decide)) (show OeisA160324.pentagonal y ≤ n by omega))
  have hz : z - 1 ≤ n.sqrt := Nat.le_sqrt'.mpr
    (le_trans (pred_sq_le_polygonal (k := 6) (by decide)) (show OeisA160324.hexagonal z ≤ n by omega))
  omega

private lemma sum_range_eq_of_support {L B : ℕ} (hBL : B ≤ L) (f : ℕ → ℕ)
    (h : ∀ i, B ≤ i → f i = 0) :
    (∑ i ∈ Finset.range L, f i) = ∑ i ∈ Finset.range B, f i := by
  symm
  apply Finset.sum_subset (Finset.range_mono hBL)
  intro i _ hi
  apply h
  simpa only [Finset.mem_range, not_lt] using hi

theorem countBox_eq_a {L n : ℕ} (h : n.sqrt + 2 ≤ L) :
    CountBox L n = OeisA160324.a n := by
  let B := n.sqrt + 2
  change CountBox L n = CountBox B n
  unfold CountBox
  calc
    _ = ∑ x ∈ Finset.range B, ∑ y ∈ Finset.range L, ∑ z ∈ Finset.range L, weight n x y z := by
      apply sum_range_eq_of_support h
      intro x hx
      apply Finset.sum_eq_zero
      intro y _
      apply Finset.sum_eq_zero
      intro z _
      exact if_neg (fun he => (Nat.not_lt_of_ge hx) (representation_bounds he).1)
    _ = ∑ x ∈ Finset.range B, ∑ y ∈ Finset.range B, ∑ z ∈ Finset.range L, weight n x y z := by
      apply Finset.sum_congr rfl
      intro x _
      apply sum_range_eq_of_support h
      intro y hy
      apply Finset.sum_eq_zero
      intro z _
      exact if_neg (fun he => (Nat.not_lt_of_ge hy) (representation_bounds he).2.1)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply sum_range_eq_of_support h
      intro z hz
      exact if_neg (fun he => (Nat.not_lt_of_ge hz) (representation_bounds he).2.2)

private lemma sum_weight_le_one (L n y z : ℕ) :
    (∑ x ∈ Finset.range L, weight n x y z) ≤ 1 := by
  by_cases h : ∃ x ∈ Finset.range L, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n
  · obtain ⟨x, hx, hrep⟩ := h
    rw [Finset.sum_eq_single x]
    · simp [weight, hrep]
    · intro x' _ hne
      apply if_neg
      intro hrep'
      have hsq : x' ^ 2 = x ^ 2 := by omega
      exact hne (Nat.pow_left_injective (n := 2) (by decide) hsq)
    · exact fun hnot => (hnot hx).elim
  · rw [Finset.sum_eq_zero]
    · decide
    · intro x hx
      exact if_neg (fun hrep => h ⟨x, hx, hrep⟩)

theorem countBox_le (L n : ℕ) : CountBox L n ≤ L ^ 2 := by
  calc
    CountBox L n =
        ∑ y ∈ Finset.range L, ∑ z ∈ Finset.range L, ∑ x ∈ Finset.range L, weight n x y z := by
      rw [CountBox, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ ≤ ∑ _y ∈ Finset.range L, ∑ _z ∈ Finset.range L, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro y _
      apply Finset.sum_le_sum
      intro z _
      exact sum_weight_le_one L n y z
    _ = L ^ 2 := by simp [pow_two]

theorem a_le (n : ℕ) : OeisA160324.a n ≤ (n.sqrt + 2) ^ 2 := by
  rw [← countBox_eq_a (L := n.sqrt + 2) (n := n) le_rfl]
  exact countBox_le _ _

/-- The radix exceeds every coefficient of the product for this entire box. -/
theorem radix_bound (s : ℕ) : (2^s : ℕ)^2 < 2^(2*s+1) := by
  rw [show 2*s+1 = s*2+1 by omega, pow_succ 2 (s*2), pow_mul]
  have h : 0 < (2^s : ℕ)^2 := by positivity
  omega

/-- Extract a coefficient with no carries from either neighboring coefficients or the high tail. -/
theorem extract (s n : ℕ) (hn : n.sqrt + 2 ≤ 2^s) :
    packedProduct (fun x => x^2) OeisA160324.pentagonal hexagonal (2^s) (2^(2*s+1)) /
      (2^(2*s+1))^n % (2^(2*s+1)) = a n := by
  have hb : 2 ≤ (2:ℕ)^(2*s+1) := by
    rw [pow_succ]
    have h : 0 < (2:ℕ)^(2*s) := by positivity
    omega
  rw [packed_digit_of_count_lt _ _ _ hb]
  · exact countBox_eq_a hn
  · intro k
    exact (countBox_le (2^s) k).trans_lt (radix_bound s)

/-- A version of the coefficient identity exposing only the original polygonal functions. -/
theorem read_count (s n : ℕ) (hn : n.sqrt + 2 ≤ 2^s) :
    ((∑ x ∈ Finset.range (2^s), (2^(2*s+1))^(x^2)) *
     (∑ y ∈ Finset.range (2^s), (2^(2*s+1))^(OeisA160324.pentagonal y)) *
     (∑ z ∈ Finset.range (2^s), (2^(2*s+1))^(hexagonal z))) /
      (2^(2*s+1))^n % (2^(2*s+1)) = a n :=
  extract s n hn

/-- All coefficients in this prefix are already the unrestricted representation counts. -/
theorem stable_prefix (s n : ℕ) (hn : n < (2^s-1)^2) :
    packedProduct (fun x => x^2) OeisA160324.pentagonal hexagonal (2^s) (2^(2*s+1)) /
      (2^(2*s+1))^n % (2^(2*s+1)) = a n := by
  have hs := Nat.sqrt_lt'.mpr hn
  apply extract
  omega

/-- Small multiplicities, including every prime power at most 128. -/
def H1 : Prop := ∀ q : ℕ, 0 < q → q ≤ 128 → ∃ n : ℕ, a n = q

/-- Each larger prime power occurs as a digit in the stable prefix of a finite product. -/
def H2 : Prop := ∀ p e : ℕ, p.Prime → 0 < e → 128 < p^e →
    ∃ s : ℕ, let L := 2^s
             let b := 2^(2*s+1)
             let M := (∑ x ∈ Finset.range L, b^(x^2)) *
                      (∑ y ∈ Finset.range L, b^(OeisA160324.pentagonal y)) *
                      (∑ z ∈ Finset.range L, b^(hexagonal z))
             p^e ∈ (Finset.range ((L-1)^2)).image (fun n => M / b^n % b)

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture3_R1_H2_R1.H1 := by
  intro small large p e hp he
  by_cases h : p^e ≤ 128
  · exact small (p^e) (pow_pos hp.pos _) h
  · obtain ⟨s,hs⟩ := large p e hp he (by omega)
    obtain ⟨n,hn,hd⟩ := Finset.mem_image.mp hs
    exact ⟨n,(stable_prefix s n (Finset.mem_range.mp hn)).symm.trans hd⟩

end OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1
