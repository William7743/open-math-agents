import OMAReductions.R_Erdos30_erdos_30_R1_H2_R2
import Mathlib

-- Credit: @William7743
/-
Sidon diameter via disjoint translates and capped fluctuations.

For k points, use t = floor(k sqrt k) consecutive shifts. Count ordered
pairs of distinct shifts for which the two translates miss one another.
The theorem many_disjoint proves the desired diameter bound whenever
this count is at least k*t, with no asymptotic restriction.

H1 is a general centered energy identity, proved below for arbitrary
finite shift sets. It uses the occupied sumset only. In the remaining
case H2 asks for the shortfall to be supplied by fluctuations of the
covering multiplicity about sqrt k, allowing at most k per occupied site.
This discards both empty sites and the excess at spikes above 2 sqrt k.
H2 is an open sufficient estimate. No diameter occurs in its statement.

Theorem threshold_obstruction verifies that K must be at least 41,
using a 40-point cut of Ruzsa's cyclic construction for p = 41.

This uses the Erdős–Turán translate method, retaining the exact loss
from absent differences. The parent by @Lexovian uses weighted windows
to prove a different, unconditional estimate with coefficient 97/50.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R1
open Finset
open scoped Classical

/-- Exact second moment on the union, including the shortfall from disjoint pairs. -/
def H1 : Prop :=
  ∀ (A T : Finset ℕ), IsSidon (A : Set ℕ) → ∀ c : ℝ,
    let F := fun u : ℕ => A.image (fun a => a + u)
    let S := T.biUnion F
    let r := fun x => ∑ u ∈ T, if x ∈ F u then (1 : ℝ) else 0
    let B := ∑ u ∈ T, ∑ v ∈ T, if u ≠ v ∧ Disjoint (F u) (F v) then (1 : ℝ) else 0
    (∑ x ∈ S, (r x - c)^2) + B =
      (A.card : ℝ) * T.card + (T.card : ℝ)^2 - T.card -
        2*c*A.card*T.card + c^2*S.card

/-- A bounded fluctuation estimate only for rulers with few missing short differences. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    let k : ℝ := A.card
    let t := ⌊k * Real.sqrt k⌋₊
    let F := fun u : ℕ => A.image (fun a => a + u)
    let S := (range t).biUnion F
    let r := fun x => ∑ u ∈ range t, if x ∈ F u then (1 : ℝ) else 0
    let B := ∑ u ∈ range t, ∑ v ∈ range t,
      if u ≠ v ∧ Disjoint (F u) (F v) then (1 : ℝ) else 0
    B < k*t → k*t - B ≤ ∑ x ∈ S, min ((r x - Real.sqrt k)^2) k

/-- Ruzsa's exponential construction in the reverse direction.  It suffices
to check one congruence per point and injectivity modulo the prime. -/
lemma exponential_sidon (A : Finset ℕ) (p : ℕ) [Fact p.Prime] (g c : ℕ)
    (code : ∀ x ∈ A, (x + c) % p = (c * g^x) % p)
    (inj : ∀ x ∈ A, ∀ y ∈ A, x % p = y % p → x = y) :
    IsSidon (A : Set ℕ) := by
  have map (x : ℕ) (hx : x ∈ A) : (x : ZMod p) + c = (c : ZMod p) * g^x := by
    have h := congrArg (fun z : ℕ => (z : ZMod p)) (code x hx)
    simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
  have unique (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ A)
      (he : (x : ZMod p) = y) : x = y := by
    exact inj x hx y hy (by simpa only [ZMod.val_natCast] using congrArg ZMod.val he)
  intro a ha b hb d hd e he eq
  have sum : (a : ZMod p) + d = b + (e : ZMod p) := by
    exact_mod_cast congrArg (fun n : ℕ => (n : ZMod p)) eq
  have prod : ((a : ZMod p) + c) * (d + (c : ZMod p)) =
      ((b : ZMod p) + c) * (e + (c : ZMod p)) := by
    rw [map a ha, map d hd, map b hb, map e he, mul_mul_mul_comm,
      mul_mul_mul_comm (c : ZMod p) ((g : ZMod p)^b), ← pow_add, ← pow_add, eq]
  have hz : ((a : ZMod p) - b) * ((a : ZMod p) - e) = 0 := by
    linear_combination ((a : ZMod p) + c) * sum - prod
  rcases mul_eq_zero.mp hz with ab | ae
  · have h := unique a ha b hb (sub_eq_zero.mp ab)
    exact Or.inl ⟨h, by omega⟩
  · have h := unique a ha e he (sub_eq_zero.mp ae)
    exact Or.inr ⟨h, by omega⟩

/- A cut of a Ruzsa ruler modulo 1640. Thus the asymptotic qualification
is essential even at size 40. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem forty :
    ∃ A : Finset ℕ, IsSidon (A : Set ℕ) ∧ A.card = 40 ∧ ∀ x ∈ A, x ≤ 1318 := by
  let A : Finset ℕ := {0, 27, 44, 50, 62, 183, 213, 274, 312, 345, 391, 420, 469, 483, 485, 488, 522, 578, 588, 635, 689, 704, 776, 777, 819, 931, 956, 967, 1015, 1037, 1041, 1092, 1101, 1159, 1190, 1266, 1273, 1286, 1294, 1318}
  have : Fact (Nat.Prime 41) := ⟨by decide⟩
  refine ⟨A, exponential_sidon A 41 6 36 ?_ ?_, ?_, ?_⟩ <;> unfold A <;> decide +kernel

theorem threshold_obstruction (K : ℕ)
    (h : ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
      ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ)^2 - (A.card : ℝ)^((3 : ℝ)/2) ≤ (b : ℝ) - a) :
    41 ≤ K := by
  obtain ⟨A, hs, hc, ht⟩ := forty
  by_contra! hK
  obtain ⟨a, _, b, hb, hbound⟩ := h A hs (by omega)
  have hmax : (b : ℝ) ≤ 1318 := by exact_mod_cast ht b hb
  rw [hc, show (3 : ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add (by norm_num),
    Real.rpow_one, ← Real.sqrt_eq_rpow] at hbound
  have hroot : Real.sqrt 40 ≤ 7 := by
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  norm_num at hbound
  linarith [Nat.cast_nonneg (α := ℝ) a]

lemma indicator_sum (U S : Finset ℕ) (h : U ⊆ S) :
    (∑ x ∈ S, if x ∈ U then (1 : ℝ) else 0) = U.card := by
  rw [sum_boole]
  congr 1
  exact congrArg Finset.card (show S.filter (· ∈ U) = U by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp (fun hx => h hx)))

lemma indicator_pair (U V S : Finset ℕ) (h : U ⊆ S) :
    (∑ x ∈ S, (if x ∈ U then (1 : ℝ) else 0) *
      (if x ∈ V then (1 : ℝ) else 0)) = (U ∩ V).card := by
  rw [← indicator_sum (U ∩ V) S (inter_subset_left.trans h)]
  apply sum_congr rfl
  intro x _
  by_cases hu : x ∈ U <;> simp [hu]

lemma translate_card (A : Finset ℕ) (u : ℕ) :
    (A.image (fun a => a + u)).card = A.card :=
  card_image_of_injective A fun _ _ he => Nat.add_right_cancel he

lemma one_intersection (A : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (u v : ℕ) (hne : u ≠ v) :
    ((A.image (fun a => a + u)) ∩ (A.image (fun a => a + v))).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨hxu, hxv⟩ := mem_inter.mp hx
  obtain ⟨hyu, hyv⟩ := mem_inter.mp hy
  obtain ⟨a, ha, ax⟩ := mem_image.mp hxu
  obtain ⟨b, hb, bx⟩ := mem_image.mp hxv
  obtain ⟨c, hc, cy⟩ := mem_image.mp hyu
  obtain ⟨d, hd, dy⟩ := mem_image.mp hyv
  rcases hA a ha b hb d hd c hc (by omega) with h | h <;> omega

lemma pair_cost (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) (u v : ℕ) :
    let F := fun w : ℕ => A.image (fun a => a + w)
    (((F u ∩ F v).card : ℝ) +
      (if u ≠ v ∧ Disjoint (F u) (F v) then (1 : ℝ) else 0)) =
      1 + (if u = v then (A.card : ℝ) - 1 else 0) := by
  intro F
  by_cases h : u = v
  · subst v
    simp [F, translate_card]
  by_cases hd : Disjoint (F u) (F v)
  · simp [h, hd, disjoint_iff_inter_eq_empty.mp hd]
  have hp : 0 < (F u ∩ F v).card :=
    card_pos.mpr (nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr hd))
  have he : (F u ∩ F v).card = 1 := le_antisymm (one_intersection A hA u v h) hp
  simp [h, hd, he]

lemma double_count (T S : Finset ℕ) (F : ℕ → Finset ℕ)
    (sub : ∀ u ∈ T, F u ⊆ S) :
    (∑ x ∈ S, (∑ u ∈ T, if x ∈ F u then (1 : ℝ) else 0)^2) =
      ∑ u ∈ T, ∑ v ∈ T, ((F u ∩ F v).card : ℝ) := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  rw [inter_comm]
  exact indicator_pair (F v) (F u) S (sub v hv)

theorem shift_energy : H1 := by
  intro A T hA c F S r B
  have sub : ∀ u ∈ T, F u ⊆ S := fun u hu x hx => mem_biUnion.mpr ⟨u, hu, hx⟩
  have mass : ∑ x ∈ S, r x = (A.card : ℝ) * T.card := by
    unfold r
    rw [sum_comm]
    calc
      _ = ∑ _u ∈ T, (A.card : ℝ) := by
        refine sum_congr rfl fun u hu => ?_
        rw [indicator_sum (F u) S (sub u hu)]
        exact congrArg Nat.cast (translate_card A u)
      _ = _ := by simp [mul_comm]
  have second : (∑ x ∈ S, (r x)^2) + B =
      (A.card : ℝ) * T.card + (T.card : ℝ)^2 - T.card := by
    unfold r B
    rw [double_count T S F sub, ← sum_add_distrib]
    calc
      _ = ∑ _u ∈ T, ((T.card : ℝ) + (A.card - 1 : ℝ)) := by
        refine sum_congr rfl fun u hu => ?_
        rw [← sum_add_distrib]
        calc
          _ = ∑ v ∈ T, (1 + if u = v then (A.card : ℝ) - 1 else 0) :=
            sum_congr rfl fun v _ => pair_cost A hA u v
          _ = _ := by rw [sum_add_distrib]; simp [hu]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, nsmul_eq_mul, mass]
  linear_combination second

lemma floor_loss (k : ℝ) (hk : 1 ≤ k) :
    (k * Real.sqrt k - (⌊k * Real.sqrt k⌋₊ : ℝ))^2 ≤ (⌊k * Real.sqrt k⌋₊ : ℝ) := by
  have hp : 0 ≤ k := by linarith
  have hs : 1 ≤ Real.sqrt k := by
    simpa using Real.sqrt_le_sqrt hk
  have hm : 1 ≤ k * Real.sqrt k := by nlinarith
  have ht : 1 ≤ ⌊k * Real.sqrt k⌋₊ := Nat.le_floor (by simpa using hm)
  have hd := Nat.floor_le (show 0 ≤ k * Real.sqrt k by positivity)
  have hu := Nat.lt_floor_add_one (k * Real.sqrt k)
  have hw : (1 : ℝ) ≤ ⌊k * Real.sqrt k⌋₊ := by exact_mod_cast ht
  refine le_trans ?_ hw
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ 1 - (k * Real.sqrt k -
    (⌊k * Real.sqrt k⌋₊ : ℝ)) by linarith)]

lemma support_lower (k t n : ℝ) (hk : 1 ≤ k)
    (loss : (k * Real.sqrt k - t)^2 ≤ t)
    (bound : k*t ≤ k*t + t^2 - t - 2*Real.sqrt k*k*t + (Real.sqrt k)^2*n) :
    k^2 ≤ n := by
  have hs := Real.sq_sqrt (show 0 ≤ k by linarith)
  rw [hs] at bound
  apply le_of_mul_le_mul_left _ (show 0 < k by linarith)
  linear_combination bound + loss - k^2 * hs

lemma support_diameter (A : Finset ℕ) (hA : 1 ≤ A.card) (t : ℕ)
    (ht : (t : ℝ) ≤ (A.card : ℝ) * Real.sqrt A.card)
    (hn : (A.card : ℝ)^2 ≤ ((range t).biUnion
      (fun u => A.image (fun a => a + u))).card) :
    ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ)^2 - (A.card : ℝ)^((3 : ℝ)/2) ≤ (b : ℝ) - a := by
  have ne : A.Nonempty := card_pos.mp hA
  refine ⟨A.min' ne, min'_mem A ne, A.max' ne, max'_mem A ne, ?_⟩
  have sub : (range t).biUnion (fun u => A.image (fun a => a + u)) ⊆
      Ico (A.min' ne) (A.max' ne + t) := by
    intro x hx
    obtain ⟨u, hu, hu'⟩ := mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu'
    exact mem_Ico.mpr ⟨le_trans (min'_le A a ha) (Nat.le_add_right _ _),
      Nat.add_lt_add_of_le_of_lt (le_max' A a ha) (mem_range.mp hu)⟩
  have hi := card_le_card sub
  rw [Nat.card_Ico] at hi
  have hh : (A.min' ne) ≤ A.max' ne + t :=
    le_trans (min'_le A _ (max'_mem A ne)) (Nat.le_add_right _ _)
  have hz := (Nat.cast_le (α := ℝ)).mpr hi
  rw [Nat.cast_sub hh, Nat.cast_add] at hz
  have hk : (0 : ℝ) < A.card := by exact_mod_cast (show 0 < A.card from hA)
  rw [show (3 : ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add hk, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  linarith

lemma diameter_from_energy (energy : H1) (A : Finset ℕ)
    (hA : IsSidon (A : Set ℕ)) (hp : 1 ≤ A.card) :
    let k : ℝ := A.card
    let t := ⌊k * Real.sqrt k⌋₊
    let F := fun u : ℕ => A.image (fun a => a + u)
    let S := (range t).biUnion F
    let r := fun x => ∑ u ∈ range t, if x ∈ F u then (1 : ℝ) else 0
    let B := ∑ u ∈ range t, ∑ v ∈ range t,
      if u ≠ v ∧ Disjoint (F u) (F v) then (1 : ℝ) else 0
    k*t ≤ (∑ x ∈ S, (r x - Real.sqrt k)^2) + B →
    ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ)^2 - (A.card : ℝ)^((3 : ℝ)/2) ≤ (b : ℝ) - a := by
  intro k t F S r B h
  have hk : 1 ≤ k := by unfold k; exact_mod_cast hp
  have ht : (t : ℝ) ≤ k * Real.sqrt k := Nat.floor_le (by positivity)
  apply support_diameter A hp t ht
  apply support_lower k t S.card hk (floor_loss k hk)
  have he := energy A (range t) hA (Real.sqrt k)
  change (∑ x ∈ S, (r x - Real.sqrt k)^2) + B =
    k * (range t).card + ((range t).card : ℝ)^2 - (range t).card -
      2 * Real.sqrt k * k * (range t).card + (Real.sqrt k)^2 * S.card at he
  rw [card_range] at he
  exact h.trans_eq he

/-- No fluctuation hypothesis is needed when enough translates are disjoint. -/
theorem many_disjoint (A : Finset ℕ) (hA : IsSidon (A : Set ℕ)) (hp : 1 ≤ A.card) :
    let k : ℝ := A.card
    let t := ⌊k * Real.sqrt k⌋₊
    let F := fun u : ℕ => A.image (fun a => a + u)
    let B := ∑ u ∈ range t, ∑ v ∈ range t,
      if u ≠ v ∧ Disjoint (F u) (F v) then (1 : ℝ) else 0
    k*t ≤ B →
    ∃ a ∈ A, ∃ b ∈ A, (A.card : ℝ)^2 - (A.card : ℝ)^((3 : ℝ)/2) ≤ (b : ℝ) - a := by
  intro k t F B h
  apply diameter_from_energy shift_energy A hA hp
  exact h.trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _))

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H2_R2.H1 := by
  rintro energy ⟨K, tail⟩
  refine ⟨max 1 K, ?_⟩
  intro A hA hK
  obtain ⟨hp, hK'⟩ := max_le_iff.mp hK
  let k : ℝ := A.card
  let t := ⌊k * Real.sqrt k⌋₊
  let F := fun u : ℕ => A.image (fun a => a + u)
  let S := (range t).biUnion F
  let r := fun x => ∑ u ∈ range t, if x ∈ F u then (1 : ℝ) else 0
  let B := ∑ u ∈ range t, ∑ v ∈ range t,
    if u ≠ v ∧ Disjoint (F u) (F v) then (1 : ℝ) else 0
  by_cases hb : k*t ≤ B
  · exact many_disjoint A hA hp hb
  apply diameter_from_energy energy A hA hp
  apply sub_le_iff_le_add.mp
  have hh : k*t - B ≤ ∑ x ∈ S, min ((r x - Real.sqrt k)^2) k :=
    tail A hA hK' (lt_of_not_ge hb)
  exact hh.trans (sum_le_sum fun _ _ => min_le_left _ _)

end OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R1

