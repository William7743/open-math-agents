import OMAReductions.R_NormalNumber_pi_normal_base_ten_R1
import Mathlib

/-!
# Two collision estimates for the decimal expansion of π

We address the nonempty-word discrepancy step of @Oceanswave's reduction.
For L = k s⁴, count ordered pairs of starting positions below n whose
length-L words coincide. Write E for this count and B for the corresponding
count after replacing each digit d by ⌊d/5⌋. The diagonal is included.

For each k ≥ 1 and s ≥ 2 the two remaining estimates are eventually
2^L B ≤ s n² and 5^L E ≤ s B. Combined they allow a factor s² over the
uniform collision rate, growing with the word length.

For a fixed k-word w, score each of the s⁴ adjacent k-words by
10^k times its indicator of equality with w, minus one. The uniform
second moment of their sum is s⁴ (10^k - 1). Cauchy–Schwarz transfers
this to the observed sliding windows. Shifting the starting positions
changes the sum only by a boundary term independent of n. Dividing by
s⁴ leaves an error of order 1/s for fixed k as n grows.

The converse follows from the uniform limiting frequencies of both
full and projected words. Both asymptotic estimates for π remain open.
-/

namespace PiCollision

open Finset
variable {B : Type*} [Fintype B] [DecidableEq B]

theorem sum_histogram (s : ℕ → B) (n : ℕ) (g : B → ℤ) :
    (∑ i ∈ range n, g (s i)) = ∑ b, (((Finset.range n).filter (fun i => s i = b)).card : ℤ) * g b := by
  have h (b : B) : (((Finset.range n).filter (fun i => s i = b)).card : ℤ) * g b =
      ∑ _i ∈ (range n).filter (fun i => s i = b), g b := by
    rw [Finset.sum_const, nsmul_eq_mul]
  simp_rw [h]
  simp_rw [Finset.sum_filter]
  conv_rhs => rw [Finset.sum_comm]
  simp

theorem weighted_sq_le (s : ℕ → B) (n : ℕ) (g : B → ℤ) :
    (∑ i ∈ range n, g (s i))^2 ≤ (∑ b : B, (((Finset.range n).filter (fun i => s i = b)).card : ℤ)^2) * ∑ b, (g b)^2 := by
  rw [sum_histogram]
  exact Finset.sum_mul_sq_le_sq_mul_sq univ (fun b => (((Finset.range n).filter (fun i => s i = b)).card : ℤ)) g

theorem energy_eq_pairs (s : ℕ → B) (n : ℕ) :
    (∑ b : B, (((Finset.range n).filter (fun i => s i = b)).card : ℤ)^2) = ∑ i ∈ range n, ∑ j ∈ range n, if s j = s i then (1 : ℤ) else 0 := by
  simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [sum_histogram s n (fun b => (((Finset.range n).filter (fun i => s i = b)).card : ℤ))]
  simp [sq]

end PiCollision

namespace PiCollision

variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem score_head_sum (w : A) (s : ℤ) :
    (∑ a : A, ((if a = w then (Fintype.card A : ℤ) - 1 else -1) + s)^2) =
      (Fintype.card A : ℤ) * ((Fintype.card A : ℤ) - 1) + Fintype.card A * s^2 := by
  let n : ℤ := Fintype.card A
  have he (a : A) :
      ((if a = w then n - 1 else -1) + s)^2 =
        (if a = w then (n - 1 + s)^2 - (-1 + s)^2 else 0) + (-1 + s)^2 := by
    by_cases h : a = w <;> simp [h]
  simp only [← show n = (Fintype.card A : ℤ) from rfl, he, Finset.sum_add_distrib]
  simp [n]
  ring

theorem score_second (w : A) (t : ℕ) :
    (∑ u : Fin t → A, (∑ j : Fin t, if u j = w then (Fintype.card A : ℤ) - 1 else -1)^2) =
      (Fintype.card A : ℤ)^t * t * ((Fintype.card A : ℤ) - 1) := by
  let score {m : ℕ} (w : A) (u : Fin m → A) : ℤ :=
    ∑ j, if u j = w then (Fintype.card A : ℤ) - 1 else -1
  change (∑ u : Fin t → A, (score w u)^2) = _
  induction t with
  | zero => simp [score]
  | succ t ih =>
    let e := Fin.consEquiv (n := t) (fun _ => A)
    have hc (a : A) (u : Fin t → A) :
        score w (e (a, u)) =
          (if a = w then (Fintype.card A : ℤ) - 1 else -1) + score w u := by
      change score w (Fin.cons a u) = _
      unfold score
      rw [Fin.sum_univ_succ]
      simp
    rw [← e.sum_comp (fun u => (score w u)^2), Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hc, score_head_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp [pow_succ]
    ring

end PiCollision

namespace PiCollision
open Finset
variable {A : Type*} [DecidableEq A] [Fintype A]

private theorem slide_bound (f : ℕ → ℤ) (C : ℤ)
    (hf : ∀ i j, |f i - f j| ≤ C) (n d : ℕ) :
    |(∑ i ∈ range n, f (i+d)) - ∑ i ∈ range n, f i| ≤ C*d := by
  have h := sum_range_add f d n
  rw [Nat.add_comm d n, sum_range_add f n d] at h
  simp only [Nat.add_comm d] at h
  rw [show (∑ i ∈ range n, f (i+d)) - ∑ i ∈ range n, f i =
      ∑ i ∈ range d, (f (n+i) - f i) by rw [sum_sub_distrib]; omega]
  calc
    _ ≤ ∑ i ∈ range d, |f (n+i) - f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range d, C := sum_le_sum fun i _ => hf _ _
    _ = C*d := by simp [mul_comm]

theorem score_slide (x : ℕ → A) (w : A) (k t n : ℕ) :
    |(∑ i ∈ range n, ∑ j : Fin t, if x (i+k*j.val) = w then (Fintype.card A : ℤ)-1 else -1) -
      (t : ℤ) * ((Fintype.card A : ℤ)*((Finset.range n).filter (fun i => x i = w)).card - n)| ≤
      (Fintype.card A : ℤ)*k*(t : ℤ)^2 := by
  let C : ℤ := Fintype.card A
  let f : ℕ → ℤ := fun i => if x i = w then C - 1 else -1
  have hc : 0 ≤ C := by unfold C; positivity
  have hf : ∀ i j, |f i - f j| ≤ C := by
    intro i j
    unfold f
    rw [abs_le]
    split_ifs <;> omega
  have hs : (∑ i ∈ range n, f i) = C * ((Finset.range n).filter (fun i => x i = w)).card - n := by
    have he : ∀ i, f i = (if x i = w then C else 0) - 1 := by
      intro i
      unfold f
      split <;> simp
    simp only [he, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
      card_range, mul_one]
    ring
  change |(∑ i ∈ range n, ∑ j : Fin t, f (i+k*j.val)) - (t : ℤ) * (C * ((Finset.range n).filter (fun i => x i = w)).card - n)| ≤ _
  rw [sum_comm, ← hs, show (t : ℤ) * (∑ i ∈ range n, f i) =
      ∑ _j : Fin t, ∑ i ∈ range n, f i by simp, ← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin t, C * (k : ℤ) * t := by
      refine sum_le_sum fun j _ => (slide_bound f C hf n (k*j.val)).trans ?_
      rw [Nat.cast_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast j.isLt.le) (by positivity)
    _ = _ := by simp [C]; ring
end PiCollision

namespace PiCollision

theorem discrepancy_of_moment_bounds (q : ℕ) (hq : 1 ≤ q) (k m : ℕ) :
    ∃ s : ℕ, 2 ≤ s ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S D : ℤ,
      S^2 ≤ (s : ℤ)^2 * (n : ℤ)^2 * (s : ℤ)^4 * ((q : ℤ)-1) →
      |S - (s : ℤ)^4 * D| ≤ (q : ℤ)*2*k*((s : ℤ)^4)^2 →
      ((m : ℤ)+1)*|D| ≤ (q : ℤ)*n := by
  let s := 4 * (q+1) * (m+1)
  have hs : 2 * (m+1) ≤ s := Nat.mul_le_mul_right _ (by omega)
  have hs2 : 2 ≤ s := by omega
  refine ⟨s, hs2, 2*k*(s^4)^2, ?_⟩
  intro n hn S D hS hD
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hs' : (2 : ℤ) * (m+1) ≤ s := by exact_mod_cast hs
  have hs2' : (2 : ℤ) ≤ s := by exact_mod_cast hs2
  have hn' : (2 : ℤ)*k*((s : ℤ)^4)^2 ≤ n := by exact_mod_cast hn
  have hsq : (q : ℤ)-1 ≤ (q : ℤ)^2 := by nlinarith [sq_nonneg ((q : ℤ)-1)]
  have hb : |S| ≤ (s : ℤ)^3 * (q*n) := by
    have hh : |S|^2 ≤ ((s : ℤ)^3 * (q*n))^2 := by
      rw [sq_abs]
      calc
        _ ≤ _ := hS
        _ ≤ (s : ℤ)^2 * (n : ℤ)^2 * (s : ℤ)^4 * (q : ℤ)^2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = _ := by ring
    exact le_of_sq_le_sq hh (by positivity)
  have he : |S - (s : ℤ)^4 * D| ≤ (s : ℤ)^3 * (q*n) := by
    calc
      _ ≤ _ := hD
      _ = (q : ℤ) * (2*k*((s : ℤ)^4)^2) := by ring
      _ ≤ (q : ℤ)*n := mul_le_mul_of_nonneg_left hn' (by positivity)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by omega))
  have hd : (s : ℤ)^4 * |D| ≤ 2 * ((s : ℤ)^3 * (q*n)) := by
    rw [← abs_of_nonneg (show 0 ≤ (s : ℤ)^4 by positivity), ← abs_mul]
    calc
      _ = |S - (S - (s : ℤ)^4 * D)| := by ring_nf
      _ ≤ |S| + |S - (s : ℤ)^4 * D| := abs_sub _ _
      _ ≤ _ := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < (s : ℤ)^4 by positivity)
  calc
    _ = ((m : ℤ)+1) * ((s : ℤ)^4 * |D|) := by ring
    _ ≤ ((m : ℤ)+1) * (2 * ((s : ℤ)^3 * (q*n))) :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (2 * ((m : ℤ)+1)) * ((s : ℤ)^3 * (q*n)) := by ring
    _ ≤ (s : ℤ) * ((s : ℤ)^3 * (q*n)) :=
      mul_le_mul_of_nonneg_right hs' (by positivity)
    _ = _ := by ring

end PiCollision

namespace PiCollision

theorem short_discrepancy {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (x : ℕ → A) (k : ℕ)
    (h : ∀ s : ℕ, 2 ≤ s → ∃ N : ℕ, ∀ n ≥ N,
      (Fintype.card A : ℤ)^(s^4) * (∑ b : Fin (s^4) → A,
        (((Finset.range n).filter (fun i =>
          (fun j : Fin (s^4) => x (i + k*j.val)) = b)).card : ℤ)^2) ≤ (s : ℤ)^2 * (n : ℤ)^2)
    (w : A) (m : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      ((m : ℤ)+1) * |(Fintype.card A : ℤ) * ((Finset.range n).filter (fun i => x i = w)).card - n| ≤ (Fintype.card A : ℤ)*n := by
  obtain ⟨s, hs, N, hN⟩ := discrepancy_of_moment_bounds (Fintype.card A) Fintype.card_pos k m
  obtain ⟨M, hM⟩ := h s hs
  refine ⟨max N M, fun n hn => ?_⟩
  let t := s^4
  let u := fun (i : ℕ) (j : Fin t) => x (i + k*j.val)
  let g := fun b : Fin t → A => ∑ j, if b j = w then (Fintype.card A : ℤ)-1 else -1
  let E := ∑ b : Fin t → A, (((Finset.range n).filter (fun i => u i = b)).card : ℤ)^2
  let S := ∑ i ∈ Finset.range n, g (u i)
  apply hN n (le_trans (le_max_left ..) hn) S _
  · have hv := weighted_sq_le u n g
    unfold g at hv
    rw [score_second] at hv
    have hq : 0 ≤ (Fintype.card A : ℤ) - 1 := by
      have hv : 0 < (Fintype.card A : ℤ) := by exact_mod_cast (Fintype.card_pos (α := A))
      omega
    calc
      S^2 ≤ _ := hv
      _ = ((Fintype.card A : ℤ)^t * E) * ((t : ℤ)*((Fintype.card A : ℤ)-1)) := by ring
      _ ≤ ((s : ℤ)^2 * (n : ℤ)^2) * ((t : ℤ)*((Fintype.card A : ℤ)-1)) :=
        mul_le_mul_of_nonneg_right (hM n ((le_max_right ..).trans hn)) (mul_nonneg (by positivity) hq)
      _ = _ := by simp [t, mul_assoc]
  · have hb := score_slide x w k t n
    have hc : 0 ≤ (Fintype.card A : ℤ) * k * (t : ℤ)^2 := by positivity
    change |S - (s : ℤ)^4 * _| ≤ _
    dsimp [S, g, u]
    simpa only [t, Nat.cast_pow] using
      (hb.trans (show (Fintype.card A : ℤ)*k*(t : ℤ)^2 ≤
                         (Fintype.card A : ℤ)*2*k*(t : ℤ)^2 by linarith))

end PiCollision

namespace PiCollision

theorem halves_card {k t : ℕ} (v : Fin t → Fin k → Fin 2) :
    (Finset.univ.filter (fun u : Fin t → Fin k → Fin 10 => (fun (j : Fin t) (o : Fin k) =>
      ((finProdFinEquiv (m := 2) (n := 5)).symm (u j o)).1) = v)).card = 5^(k*t) := by
  let e : {u : Fin t → Fin k → Fin 10 // (fun (j : Fin t) (o : Fin k) =>
      ((finProdFinEquiv (m := 2) (n := 5)).symm (u j o)).1) = v} ≃ (Fin t → Fin k → Fin 5) :=
    { toFun := fun u j o => (finProdFinEquiv.symm (u.val j o) : Fin 2 × Fin 5).2
      invFun := fun z => ⟨fun j o => finProdFinEquiv (v j o, z j o), by
        funext j o
        simp⟩
      left_inv := by
        intro u
        apply Subtype.ext
        funext j o
        dsimp only
        rw [← congrFun (congrFun u.property j) o]
        exact (finProdFinEquiv (m := 2) (n := 5)).apply_symm_apply _
      right_inv := by
        intro z
        funext j o
        simp }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  simp [pow_mul]

private theorem freq_of_discrepancy (d : ℕ) (a : ℕ → ℕ)
    (h : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((m : ℤ)+1) * |(10 : ℤ)^d * a n - n| ≤ (10 : ℤ)^d * n) :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / n) Filter.atTop
      (nhds (1 / (10 : ℝ)^d)) := by
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := h m
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb : ((m : ℝ)+1) * |(10 : ℝ)^d * a n - n| ≤ (10 : ℝ)^d * n := by
    exact_mod_cast hN n (by omega)
  rw [Real.dist_eq, show (a n : ℝ) / n - 1 / (10 : ℝ)^d =
    ((10 : ℝ)^d * a n - n) / (10^d * n) by field_simp, abs_div,
    abs_of_pos (show (0 : ℝ) < 10^d * n by positivity)]
  refine lt_of_le_of_lt (b := 1 / ((m : ℝ)+1)) ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact hb
  · rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hε).mp hm]

theorem piWord_hits (k n : ℕ) (w : Fin k → Fin 10) :
    ((Finset.range n).filter (fun i => (fun j : Fin k =>
      (⟨NormalNumber.digitSeq 10 Real.pi (i+j.val), Nat.mod_lt _ (by decide : 0 < 10)⟩ : Fin 10)) = w)).card = ((Finset.range n).filter (fun i =>
      ∀ j : Fin k, NormalNumber.digitSeq 10 Real.pi (i+j.val) = (w j).val)).card := by
  congr 1
  apply Finset.filter_congr
  intro i _
  exact ⟨fun h j => congrArg Fin.val (congrFun h j), fun h => funext fun j => Fin.ext (h j)⟩

theorem matrix_piWord (k t i : ℕ) :
    let e : (Fin t → Fin k → Fin 10) ≃ (Fin (k*t) → Fin 10) :=
      (Equiv.curry (Fin t) (Fin k) (Fin 10)).symm.trans
        (Equiv.arrowCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm t k))) (Equiv.refl _))
    e.symm (fun j : Fin (k*t) =>
      (⟨NormalNumber.digitSeq 10 Real.pi (i+j.val), Nat.mod_lt _ (by decide : 0 < 10)⟩ : Fin 10)) = (fun (j : Fin t) (o : Fin k) =>
      (⟨NormalNumber.digitSeq 10 Real.pi (i + k*j.val + o.val),
        Nat.mod_lt _ (by decide : 0 < 10)⟩ : Fin 10)) := by
  intro e
  funext j o
  apply Fin.ext
  change NormalNumber.digitSeq 10 Real.pi (i + (o.val + k*j.val)) =
    NormalNumber.digitSeq 10 Real.pi (i + k*j.val + o.val)
  rw [Nat.add_comm o.val, Nat.add_assoc]

theorem matrix_hits {k t : ℕ} (U : Fin t → Fin k → Fin 10) (n : ℕ) :
    let e : (Fin t → Fin k → Fin 10) ≃ (Fin (k*t) → Fin 10) :=
      (Equiv.curry (Fin t) (Fin k) (Fin 10)).symm.trans
        (Equiv.arrowCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm t k))) (Equiv.refl _))
    ((Finset.range n).filter (fun i => (fun (j : Fin t) (o : Fin k) =>
      (⟨NormalNumber.digitSeq 10 Real.pi (i + k*j.val + o.val),
        Nat.mod_lt _ (by decide : 0 < 10)⟩ : Fin 10)) = U)).card =
    ((Finset.range n).filter (fun i => (fun j : Fin (k*t) =>
      (⟨NormalNumber.digitSeq 10 Real.pi (i+j.val), Nat.mod_lt _ (by decide : 0 < 10)⟩ : Fin 10)) = e U)).card := by
  intro e
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [← matrix_piWord k t i]
  exact e.symm_apply_eq

theorem matrix_freq (h : OMA.R_NormalNumber_pi_normal_base_ten_R1.H2)
    {k t : ℕ} (hk : 1 ≤ k) (ht : 1 ≤ t) (U : Fin t → Fin k → Fin 10) :
    Filter.Tendsto (fun n : ℕ => (((Finset.range n).filter (fun i => (fun (j : Fin t) (o : Fin k) =>
      (⟨NormalNumber.digitSeq 10 Real.pi (i + k*j.val + o.val),
        Nat.mod_lt _ (by decide : 0 < 10)⟩ : Fin 10)) = U)).card : ℝ) / n)
      Filter.atTop (nhds (1 / (10 : ℝ)^(k*t))) := by
  let e : (Fin t → Fin k → Fin 10) ≃ (Fin (k*t) → Fin 10) :=
      (Equiv.curry (Fin t) (Fin k) (Fin 10)).symm.trans
        (Equiv.arrowCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm t k))) (Equiv.refl _))
  apply freq_of_discrepancy
  simp only [matrix_hits, piWord_hits]
  exact h (k*t) (Nat.mul_pos hk ht) _ (fun j => (e U j).isLt)

end PiCollision

namespace PiCollision

open Finset Filter Topology
variable {B C : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype C] [DecidableEq C]

theorem uniform_energy (s : ℕ → B)
    (h : ∀ b, Tendsto (fun n => (((Finset.range n).filter (fun i => s i = b)).card : ℝ) / n) atTop
      (𝓝 (1 / (Fintype.card B : ℝ)))) :
    Tendsto (fun n => ((∑ b : B, (((Finset.range n).filter (fun i => s i = b)).card : ℤ)^2) : ℝ) / (n : ℝ)^2) atTop
      (𝓝 (1 / (Fintype.card B : ℝ))) := by
  have ht := tendsto_finsetSum univ (fun b _ => (h b).pow 2)
  have hp : (Fintype.card B : ℝ) ≠ 0 := by positivity
  have he : (∑ _b : B, (1 / (Fintype.card B : ℝ))^2) =
      1 / (Fintype.card B : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    field_simp
  rw [he] at ht
  simpa only [Int.cast_sum, Int.cast_pow, Int.cast_natCast, sum_div, div_pow] using ht

theorem uniform_project (s : ℕ → B) (f : B → C) (K : ℕ)
    (hf : ∀ c, (univ.filter (fun b => f b = c)).card = K)
    (h : ∀ b, Tendsto (fun n => (((Finset.range n).filter (fun i => s i = b)).card : ℝ) / n) atTop
      (𝓝 (1 / (Fintype.card B : ℝ)))) (c : C) :
    Tendsto (fun n => (((Finset.range n).filter (fun i => (f ∘ s) i = c)).card : ℝ) / n) atTop
      (𝓝 (1 / (Fintype.card C : ℝ))) := by
  have hc : Fintype.card B = Fintype.card C * K := by
    have ht := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset B))
      (t := (univ : Finset C)) (f := f) (by simp [Set.MapsTo])
    simpa [hf] using ht
  have hm (n : ℕ) : ((Finset.range n).filter (fun i => (f ∘ s) i = c)).card =
      ∑ b ∈ univ.filter (fun b => f b = c), ((Finset.range n).filter (fun i => s i = b)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [Function.comp_apply]
  have ht := tendsto_finsetSum (univ.filter (fun b => f b = c)) (fun b _ => h b)
  have he : (∑ _b ∈ univ.filter (fun b => f b = c), 1 / (Fintype.card B : ℝ)) =
      1 / (Fintype.card C : ℝ) := by
    have hp : (Fintype.card B : ℝ) ≠ 0 := by positivity
    have : Nonempty C := ⟨c⟩
    rw [sum_const, hf, nsmul_eq_mul]
    field_simp
    norm_cast
    simpa [Nat.mul_comm] using hc.symm
  rw [he] at ht
  simpa only [hm, Nat.cast_sum, sum_div] using ht

end PiCollision

namespace PiCollision
open Finset

private theorem prefixWord_eq (i : ℕ) (hi : i < 20) :
    NormalNumber.digitSeq 10 Real.pi i = 14159265358979323846 / 10^(19-i) % 10 := by
  have hf : ⌊Real.pi⌋ = 3 := by
    rw [Int.floor_eq_iff]
    norm_num
    constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  have hd : ⌊(10 : ℝ)^20 * Int.fract Real.pi⌋₊ = 14159265358979323846 := by
    rw [Nat.floor_eq_iff (mul_nonneg (by positivity) (Int.fract_nonneg _)), Int.fract, hf]
    norm_num
    constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]
  rw [NormalNumber.digitSeq, ← hd, ← Nat.floor_div_natCast]
  push_cast
  rw [eq_div_iff (by positivity) |>.mpr (show (10 : ℝ)^(i+1) * Int.fract Real.pi *
      10^(19-i) = 10^20 * Int.fract Real.pi by
    rw [mul_right_comm, ← pow_add, show i+1+(19-i) = 20 by omega])]

private theorem energy_prefix {B : Type} [DecidableEq B]
    (x y : ℕ → B) (n : ℕ) (h : ∀ i < n, x i = y i) :
    (∑ i ∈ range n, ∑ j ∈ range n, if x j = x i then (1 : ℤ) else 0) =
    (∑ i ∈ range n, ∑ j ∈ range n, if y j = y i then (1 : ℤ) else 0) := by
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
    rw [h i (mem_range.mp hi), h j (mem_range.mp hj)]

set_option maxHeartbeats 1000000 in
theorem prefix_matrix_energy :
    let x := fun (i : ℕ) (k : Fin 16) => NormalNumber.digitSeq 10 Real.pi (i + k.val)
    let z := fun (i : ℕ) (k : Fin 16) => x i k / 5
    (∑ i ∈ range 5, ∑ j ∈ range 5, if x j = x i then (1 : ℤ) else 0) = 5 ∧
    (∑ i ∈ range 5, ∑ j ∈ range 5, if z j = z i then (1 : ℤ) else 0) = 5 := by
  intro x z
  let y := fun (i : ℕ) (k : Fin 16) => 14159265358979323846 / 10^(19-(i+k.val)) % 10
  have h (i : ℕ) (hi : i < 5) : x i = y i := by
    funext k
    exact prefixWord_eq _ (by omega)
  rw [energy_prefix x y 5 h, energy_prefix z (fun i k => y i k / 5) 5
    (fun i hi => by funext k; exact congrArg (fun f : Fin 16 → ℕ => f k / 5) (h i hi))]
  unfold y
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem prefix_digit_energy :
    let x := NormalNumber.digitSeq 10 Real.pi
    let z := fun i => x i / 5
    (∑ i ∈ range 20, ∑ j ∈ range 20, if x j = x i then (1 : ℤ) else 0) = 48 ∧
    (∑ i ∈ range 20, ∑ j ∈ range 20, if z j = z i then (1 : ℤ) else 0) = 202 := by
  intro x z
  let y := fun i : ℕ => 14159265358979323846 / 10^(19-i) % 10
  rw [energy_prefix x y 20 prefixWord_eq, energy_prefix z (fun i => y i / 5) 20
    (fun i hi => congrArg (fun a : ℕ => a / 5) (prefixWord_eq i hi))]
  unfold y
  decide +kernel

end PiCollision

namespace OMA.R_NormalNumber_pi_normal_base_ten_R1_H2_R1

/-- Collision count after replacing each decimal digit by its half. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ, 2 ≤ s →
    let a : ℕ → Fin (s^4) → Fin k → Fin 10 := fun i j o =>
      ⟨NormalNumber.digitSeq 10 Real.pi (i + k*j.val + o.val), Nat.mod_lt _ (by decide : 0 < 10)⟩
    let f : (Fin (s^4) → Fin k → Fin 10) → Fin (s^4) → Fin k → Fin 2 :=
      fun u j o => ((finProdFinEquiv (m := 2) (n := 5)).symm (u j o)).1
    ∃ N : ℕ, ∀ n ≥ N,
      (2 : ℤ)^(k*s^4) * (∑ b : Fin (s^4) → Fin k → Fin 2,
        (((Finset.range n).filter (fun i => f (a i) = b)).card : ℤ)^2) ≤ (s : ℤ)*(n : ℤ)^2

/-- Count of exact matches relative to the count of projected matches. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ s : ℕ, 2 ≤ s →
    let a : ℕ → Fin (s^4) → Fin k → Fin 10 := fun i j o =>
      ⟨NormalNumber.digitSeq 10 Real.pi (i + k*j.val + o.val), Nat.mod_lt _ (by decide : 0 < 10)⟩
    let f : (Fin (s^4) → Fin k → Fin 10) → Fin (s^4) → Fin k → Fin 2 :=
      fun u j o => ((finProdFinEquiv (m := 2) (n := 5)).symm (u j o)).1
    ∃ N : ℕ, ∀ n ≥ N,
      (5 : ℤ)^(k*s^4) * (∑ b : Fin (s^4) → Fin k → Fin 10,
        (((Finset.range n).filter (fun i => a i = b)).card : ℤ)^2) ≤
      (s : ℤ) * (∑ b : Fin (s^4) → Fin k → Fin 2,
        (((Finset.range n).filter (fun i => f (a i) = b)).card : ℤ)^2)

end OMA.R_NormalNumber_pi_normal_base_ten_R1_H2_R1

namespace OMA.R_NormalNumber_pi_normal_base_ten_R1_H2_R1

open PiCollision

theorem main : H1 → H2 → OMA.R_NormalNumber_pi_normal_base_ten_R1.H2 := by
  intro h1 h2 k hk w hw m
  let v : Fin k → Fin 10 := fun j => ⟨w j, hw j⟩
  let x : ℕ → Fin k → Fin 10 := fun i j =>
    ⟨NormalNumber.digitSeq 10 Real.pi (i + j.val), Nat.mod_lt _ (by decide : 0 < 10)⟩
  have hm := short_discrepancy x k (fun s hs => by
    obtain ⟨M, hM⟩ := h1 k hk s hs
    obtain ⟨N, hN⟩ := h2 k hk s hs
    refine ⟨max M N, fun n hn => ?_⟩
    let a := fun (i : ℕ) (j : Fin (s^4)) => x (i + k*j.val)
    let f : (Fin (s^4) → Fin k → Fin 10) → Fin (s^4) → Fin k → Fin 2 :=
      fun u j o => ((finProdFinEquiv (m := 2) (n := 5)).symm (u j o)).1
    let E := ∑ b : Fin (s^4) → Fin k → Fin 10,
      (((Finset.range n).filter (fun i => a i = b)).card : ℤ)^2
    let B := ∑ b : Fin (s^4) → Fin k → Fin 2,
      (((Finset.range n).filter (fun i => f (a i) = b)).card : ℤ)^2
    have hp : (Fintype.card (Fin k → Fin 10) : ℤ)^(s^4) =
        (2 : ℤ)^(k*s^4) * (5 : ℤ)^(k*s^4) := by
      simp [← mul_pow, ← pow_mul]
    rw [hp]
    change _ * E ≤ _
    calc
      _ = (2 : ℤ)^(k*s^4) * ((5 : ℤ)^(k*s^4) * E) := by ring
      _ ≤ (2 : ℤ)^(k*s^4) * ((s : ℤ)*B) :=
        mul_le_mul_of_nonneg_left (hN n ((le_max_right ..).trans hn)) (by positivity)
      _ = (s : ℤ) * ((2 : ℤ)^(k*s^4) * B) := by ring
      _ ≤ (s : ℤ) * ((s : ℤ)*(n : ℤ)^2) :=
        mul_le_mul_of_nonneg_left (hM n ((le_max_left ..).trans hn)) (by positivity)
      _ = _ := by ring) v m
  simpa only [x, piWord_hits, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, v] using hm

end OMA.R_NormalNumber_pi_normal_base_ten_R1_H2_R1

namespace OMA.R_NormalNumber_pi_normal_base_ten_R1_H2_R1

open PiCollision Filter Topology

private theorem scaled_energy {B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    (a : ℕ → B) (h : ∀ b, Tendsto (fun n => (((Finset.range n).filter (fun i => a i = b)).card : ℝ) / n) atTop
      (𝓝 (1 / (Fintype.card B : ℝ)))) :
    Tendsto (fun n => (Fintype.card B : ℝ) * (∑ b, (((Finset.range n).filter (fun i => a i = b)).card : ℤ)^2) / (n : ℝ)^2) atTop (𝓝 1) := by
  have hp : (Fintype.card B : ℝ) ≠ 0 := by positivity
  simpa only [← mul_div_assoc, mul_one, div_self hp, Int.cast_sum, Int.cast_pow, Int.cast_natCast] using
    (uniform_energy a h).const_mul (Fintype.card B : ℝ)

theorem necessary : OMA.R_NormalNumber_pi_normal_base_ten_R1.H2 → H1 ∧ H2 := by
  intro h
  have both (k : ℕ) (hk : 1 ≤ k) (s : ℕ) (hs : 2 ≤ s) :
      let a : ℕ → Fin (s^4) → Fin k → Fin 10 := fun i j o =>
        ⟨NormalNumber.digitSeq 10 Real.pi (i + k*j.val + o.val), Nat.mod_lt _ (by decide : 0 < 10)⟩
      let f : (Fin (s^4) → Fin k → Fin 10) → Fin (s^4) → Fin k → Fin 2 :=
        fun u j o => ((finProdFinEquiv (m := 2) (n := 5)).symm (u j o)).1
      ∀ᶠ n : ℕ in atTop,
        (2 : ℤ)^(k*s^4) * (∑ b, (((Finset.range n).filter (fun i => (f ∘ a) i = b)).card : ℤ)^2) ≤ (s : ℤ)*(n : ℤ)^2 ∧
        (5 : ℤ)^(k*s^4) * (∑ b, (((Finset.range n).filter (fun i => a i = b)).card : ℤ)^2) ≤ (s : ℤ)*(∑ b, (((Finset.range n).filter (fun i => (f ∘ a) i = b)).card : ℤ)^2) := by
    intro a f
    have hf (b : Fin (s^4) → Fin k → Fin 10) :
        Tendsto (fun n => (((Finset.range n).filter (fun i => a i = b)).card : ℝ) / n) atTop
          (𝓝 (1 / (Fintype.card (Fin (s^4) → Fin k → Fin 10) : ℝ))) := by
      simpa [← pow_mul, a] using
        matrix_freq h hk (show 1 ≤ s^4 from Nat.one_le_pow 4 s (by omega)) b
    have hu := scaled_energy a hf
    have hv := scaled_energy (f ∘ a)
      (uniform_project a f (5^(k*s^4)) (fun c => halves_card c) hf)
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] at hu hv
    have hs' : (1 : ℝ) < s := by exact_mod_cast (show 1 < s by omega)
    have hlt := hu.eventually_lt ((hv.const_mul (s : ℝ))) (by simpa using hs')
    filter_upwards [hv.eventually (gt_mem_nhds hs'), hlt, eventually_gt_atTop 0] with n hn hm hn0
    have hp : 0 < (n : ℝ)^2 := by positivity
    constructor
    · exact_mod_cast ((div_lt_iff₀ hp).mp hn).le
    · rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hp,
        show (10 : ℝ)^(k*s^4) = 2^(k*s^4) * 5^(k*s^4) by rw [← mul_pow]; norm_num,
        mul_assoc, mul_left_comm (s : ℝ)] at hm
      exact_mod_cast (lt_of_mul_lt_mul_left hm (by positivity)).le
  exact ⟨fun k hk s hs => eventually_atTop.1 ((both k hk s hs).mono fun _ hn => hn.1),
    fun k hk s hs => eventually_atTop.1 ((both k hk s hs).mono fun _ hn => hn.2)⟩

end OMA.R_NormalNumber_pi_normal_base_ten_R1_H2_R1
