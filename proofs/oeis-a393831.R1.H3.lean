import OMAReductions.R_oeis_a393831_R1
import Mathlib

/-!
# Taking the logarithm of an all-orders expansion

At order k, replace the vanishing part by its degree-k polynomial and use the
Taylor remainder for log(1-x). Coefficients through degree k depend only on
that truncation, so the diagonal coefficients work simultaneously at all orders.
-/

open scoped BigOperators

namespace Log393

noncomputable def U (b : ℕ → ℝ) (k : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range k, Polynomial.monomial (j + 1) (-b (j + 1))

noncomputable def L (b : ℕ → ℝ) (k : ℕ) : Polynomial ℝ :=
  -(∑ i ∈ Finset.range k, Polynomial.C (1 / ((i : ℝ) + 1)) * (U b k) ^ (i + 1))

private theorem U_coeff_le (b : ℕ → ℝ) {j k d : ℕ} (h : j ≤ k) (hd : d ≤ j) :
    (U b k).coeff d = (U b j).coeff d := by
  simp only [U, Polynomial.finsetSum_coeff]
  symm
  apply Finset.sum_subset (Finset.range_mono h)
  intro i _ hi
  have hji : j ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
  exact Polynomial.coeff_monomial_of_ne _ (by omega)

private theorem U_pow_coeff_le (b : ℕ → ℝ) {j k : ℕ} (h : j ≤ k) (n : ℕ) :
    ((U b k) ^ n).coeff j = ((U b j) ^ n).coeff j := by
  have hU : Polynomial.X ^ (j + 1) ∣ U b k - U b j := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro d hd
    rw [Polynomial.coeff_sub, U_coeff_le b h (by omega), sub_self]
  have hpow := hU.trans (sub_dvd_pow_sub_pow (U b k) (U b j) n)
  exact sub_eq_zero.mp (by
    simpa only [Polynomial.coeff_sub] using
      Polynomial.X_pow_dvd_iff.mp hpow j (Nat.lt_succ_self j))

private theorem U_pow_coeff_eq_zero (b : ℕ → ℝ) (k : ℕ) {j n : ℕ} (h : j < n) :
    ((U b k) ^ n).coeff j = 0 := by
  have hU : Polynomial.X ∣ U b k := by
    apply Polynomial.X_dvd_iff.mpr
    simp [U, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_succ]
  exact Polynomial.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hU n) j h

theorem L_coeff_stable (b : ℕ → ℝ) {j k : ℕ} (h : j ≤ k) :
    (L b k).coeff j = (L b j).coeff j := by
  simp only [L, Polynomial.coeff_neg, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  apply congrArg (fun x : ℝ => -x)
  calc
    _ = ∑ i ∈ Finset.range j, (1 / ((i : ℝ) + 1)) * ((U b k) ^ (i + 1)).coeff j := by
      symm
      apply Finset.sum_subset (Finset.range_mono h)
      intro i _ hi
      have hji : j ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
      rw [U_pow_coeff_eq_zero b k (Nat.lt_succ_of_le hji), mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [U_pow_coeff_le b h]

end Log393

namespace Log393

/-- The first four coefficients of the truncated logarithm. -/
theorem low_coeff (b : ℕ → ℝ) :
    (L b 0).coeff 0 = 0 ∧
    (L b 1).coeff 1 = b 1 ∧
    (L b 2).coeff 2 = b 2 - (b 1)^2 / 2 ∧
    (L b 3).coeff 3 = b 3 - b 1 * b 2 + (b 1)^3 / 3 := by
  have coeff_mul_range (p q : Polynomial ℝ) (n : ℕ) :
      (p * q).coeff n = ∑ j ∈ Finset.range (n + 1), p.coeff j * q.coeff (n - j) := by
    rw [Polynomial.coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) n
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [L, U, Finset.sum_range_succ, Polynomial.coeff_neg, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_monomial, pow_succ, coeff_mul_range] <;>
    ring

end Log393

namespace Log393

noncomputable def T (k : ℕ) : Polynomial ℝ :=
  -(∑ i ∈ Finset.range k, Polynomial.C (1 / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1))

theorem eval_T (k : ℕ) (x : ℝ) :
    (T k).eval x = -(∑ i ∈ Finset.range k, x ^ (i + 1) / ((i : ℝ) + 1)) := by
  simp only [T, Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [one_div, mul_comm, div_eq_mul_inv]

theorem eval_L (b : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    (L b k).eval x = (T k).eval ((U b k).eval x) := by
  simp only [L, T, Polynomial.eval_neg, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

theorem eval_U (b : ℕ → ℝ) (hb : b 0 = 1) (k n : ℕ) :
    (U b k).eval ((n : ℝ)⁻¹) = 1 - ∑ j ∈ Finset.range (k + 1), b j / (n : ℝ) ^ j := by
  rw [Finset.sum_range_succ']
  simp [hb, U, Polynomial.eval_finsetSum, Polynomial.eval_monomial, inv_pow, div_eq_mul_inv,
    Finset.sum_neg_distrib, sub_eq_add_neg]

end Log393

open Filter Topology BigOperators

namespace Log393

theorem poly_trunc_limit (P : Polynomial ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ)^k *
      (P.eval ((n : ℝ)⁻¹) - ∑ j ∈ Finset.range (k + 1), P.coeff j / (n : ℝ)^j))
      atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    refine Tendsto.congr' (Eventually.of_forall fun n => ?_) (by simpa using hP.add hQ)
    simp only [Polynomial.eval_add, Polynomial.coeff_add, add_div, Finset.sum_add_distrib]
    ring
  | monomial j c =>
    have hsum (n : ℕ) :
        (∑ i ∈ Finset.range (k + 1), ((Polynomial.monomial j) c).coeff i / (n : ℝ)^i) =
          if j ∈ Finset.range (k + 1) then c / (n : ℝ)^j else 0 := by
      rw [← Finset.sum_ite_eq _ j (fun i => c / (n : ℝ)^i)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Polynomial.coeff_monomial]
      split <;> simp_all
    simp only [Polynomial.eval_monomial, hsum]
    by_cases hj : j ≤ k
    · have hjmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      simp [hjmem, inv_pow, ← div_eq_mul_inv]
    · have hjnotmem : j ∉ Finset.range (k + 1) := by
        simpa [Finset.mem_range] using hj
      have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hpos : j - k ≠ 0 := by omega
      have hlim : Tendsto (fun n : ℕ => c * ((n : ℝ)⁻¹)^(j - k)) atTop (𝓝 0) := by
        simpa [zero_pow hpos] using (hinv.pow (j - k)).const_mul c
      refine Tendsto.congr' ?_ hlim
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [hjnotmem, ↓reduceIte, sub_zero]
      have hsplit : ((n : ℝ)⁻¹)^j = ((n : ℝ)⁻¹)^k * ((n : ℝ)⁻¹)^(j - k) := by
        conv_lhs => rw [← Nat.add_sub_of_le (show k ≤ j by omega), pow_add]
      rw [hsplit]
      calc
        c * ((n : ℝ)⁻¹)^(j - k) =
            ((n : ℝ)^k * ((n : ℝ)⁻¹)^k) * (c * ((n : ℝ)⁻¹)^(j - k)) := by
          rw [inv_pow (n : ℝ) k, mul_inv_cancel₀ (pow_ne_zero _ hn0), one_mul]
        _ = _ := by ring

end Log393

open Filter Topology

namespace Log393

theorem poly_perturb_limit (P : Polynomial ℝ) (u v : ℕ → ℝ) (k : ℕ)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (h : Tendsto (fun n : ℕ => (n : ℝ)^k * (u n - v n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n : ℝ)^k * (P.eval (u n) - P.eval (v n))) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add P Q hP hQ =>
    have hsum := hP.add hQ
    rw [add_zero] at hsum
    convert hsum using 1
    funext n
    simp only [Polynomial.eval_add]
    ring
  | monomial j a ih =>
    let Q : Polynomial ℝ := Polynomial.C a * Polynomial.X ^ j
    change Tendsto (fun n : ℕ => (n : ℝ)^k * (Q.eval (u n) - Q.eval (v n))) atTop (𝓝 0) at ih
    have hQ : Tendsto (fun n : ℕ => Q.eval (v n)) atTop (𝓝 (Q.eval 0)) :=
      (Q.continuousAt (a := 0)).tendsto.comp hv
    have hmul := (ih.mul hu).add (hQ.mul h)
    simp only [mul_zero, add_zero] at hmul
    rw [pow_succ, ← mul_assoc]
    change Tendsto (fun n : ℕ => (n : ℝ)^k *
      ((Q * Polynomial.X).eval (u n) - (Q * Polynomial.X).eval (v n))) atTop (𝓝 0)
    convert hmul using 1
    funext n
    simp only [Polynomial.eval_mul, Polynomial.eval_X]
    ring


end Log393

open scoped BigOperators Topology
open Filter

namespace Log393

theorem taylor_limit (u : ℕ → ℝ) (b : ℝ) (hu : Tendsto u atTop (𝓝 0))
    (hscale : Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 b)) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ k *
      (Real.log (1 - u n) + ∑ i ∈ Finset.range k, (u n) ^ (i + 1) / ((i : ℝ) + 1)))
      atTop (𝓝 0) := by
  have huabs : Tendsto (fun n => |u n|) atTop (𝓝 0) := by simpa using hu.abs
  have hnum : Tendsto (fun n : ℕ => |(n : ℝ) * u n| ^ k * |u n|) atTop (𝓝 0) := by
    simpa using (hscale.abs.pow k).mul huabs
  have hden : Tendsto (fun n : ℕ => 1 - |u n|) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub huabs
  have hbound : Tendsto
      (fun n : ℕ => (|(n : ℝ) * u n| ^ k * |u n|) / (1 - |u n|)) atTop (𝓝 0) := by
    change Tendsto ((fun n : ℕ => |(n : ℝ) * u n| ^ k * |u n|) /
      (fun n : ℕ => 1 - |u n|)) atTop (𝓝 0)
    simpa only [zero_div] using hnum.div hden one_ne_zero
  have hevent : ∀ᶠ n in atTop, |u n| < 1 :=
    huabs.eventually (gt_mem_nhds zero_lt_one)
  refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hbound
  filter_upwards [hevent] with n hn
  have hn_pow : 0 ≤ (n : ℝ) ^ k := by positivity
  have htaylor := Real.abs_log_sub_add_sum_range_le hn k
  calc
    _ = (n : ℝ) ^ k *
        |Real.log (1 - u n) + ∑ i ∈ Finset.range k, (u n) ^ (i + 1) / ((i : ℝ) + 1)| := by
      rw [Function.comp_apply, abs_mul, abs_of_nonneg hn_pow]
    _ ≤ (n : ℝ) ^ k * (|u n| ^ (k + 1) / (1 - |u n|)) :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm] using htaylor) hn_pow
    _ = _ := by
      have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [abs_mul, abs_of_nonneg hn_nonneg, mul_pow, pow_succ,
        ← mul_div_assoc, mul_assoc]

end Log393

open scoped BigOperators Topology
open Filter

namespace Log393

theorem input_limits (g b : ℕ → ℝ) (a : ℝ) (hb : b 0 = 1)
    (h : ∀ k : ℕ, Tendsto (fun n : ℕ => (n : ℝ) ^ k *
      (Real.exp a * g n - ∑ j ∈ Finset.range (k + 1), b j / (n : ℝ) ^ j))
      atTop (𝓝 0)) :
    let u := fun n => 1 - Real.exp a * g n
    Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * u n) atTop (𝓝 (-b 1)) ∧
      (∀ᶠ n in atTop, Real.log (g n) = Real.log (1 - u n) - a) := by
  dsimp only
  have hzero : Tendsto (fun n : ℕ => Real.exp a * g n - 1) atTop (𝓝 0) := by
    simpa [hb] using h 0
  have hu : Tendsto (fun n : ℕ => 1 - Real.exp a * g n) atTop (𝓝 0) := by
    simpa only [neg_sub, neg_zero] using hzero.neg
  have hone : Tendsto (fun n : ℕ => (n : ℝ) *
      (Real.exp a * g n - (1 + b 1 / (n : ℝ)))) atTop (𝓝 0) := by
    simpa [Finset.sum_range_succ, hb] using h 1
  have hshift : Tendsto (fun n : ℕ =>
      -((n : ℝ) * (Real.exp a * g n - (1 + b 1 / (n : ℝ)))) - b 1)
      atTop (𝓝 (-b 1)) := by
    simpa only [neg_zero, zero_sub] using hone.neg.sub_const (b 1)
  refine ⟨hu, hshift.congr' ?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  · filter_upwards [hu.eventually (gt_mem_nhds zero_lt_one)] with n hn
    change 1 - Real.exp a * g n < 1 at hn
    have hexp : 0 < Real.exp a := Real.exp_pos a
    have hprod : 0 < Real.exp a * g n := by linarith
    have hg : 0 < g n := (mul_pos_iff_of_pos_left hexp).1 hprod
    rw [show 1 - (1 - Real.exp a * g n) = Real.exp a * g n by ring,
      Real.log_mul hexp.ne' hg.ne', Real.log_exp]
    ring

end Log393

open Filter Topology BigOperators Log393

theorem OMA.solution : OMA.R_oeis_a393831_R1.H3 := by
  intro g b a hb h
  let u := fun n : ℕ => 1 - Real.exp a * g n
  obtain ⟨hu, hs, hlog⟩ := input_limits g b a hb h
  let c := fun j : ℕ => (L b j).coeff j - if j = 0 then a else 0
  obtain ⟨h0, h1, h2, h3⟩ := low_coeff b
  refine ⟨c, by simp [c,h0], by simp [c,h1], by simp [c,h2], by simp [c,h3], ?_⟩
  intro k
  let v := fun n : ℕ => (U b k).eval ((n:ℝ)⁻¹)
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hzero : (U b k).eval 0 = 0 := by
    simp [U, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  have hv : Tendsto v atTop (𝓝 0) := by
    rw [← hzero]
    exact (U b k).continuous.continuousAt.tendsto.comp hinv
  have huv : Tendsto (fun n : ℕ => (n:ℝ)^k*(u n-v n)) atTop (𝓝 0) := by
    apply Tendsto.congr' (Eventually.of_forall fun n => ?_) (by simpa using (h k).neg)
    dsimp only [u,v]
    rw [eval_U b hb k n]
    ring
  have ht := taylor_limit u (-b 1) hu hs k
  have hp := poly_perturb_limit (T k) u v k hu hv huv
  have hr := poly_trunc_limit (L b k) k
  have hsum (n : ℕ) : (∑ j ∈ Finset.range (k+1), c j/(n:ℝ)^j) =
      (∑ j ∈ Finset.range (k+1), (L b k).coeff j/(n:ℝ)^j)-a := by
    have hc (j : ℕ) (hj : j ∈ Finset.range (k+1)) :
        c j/(n:ℝ)^j = (L b k).coeff j/(n:ℝ)^j - (if j=0 then a else 0)/(n:ℝ)^j := by
      rw [L_coeff_stable b (show j ≤ k by simpa [Finset.mem_range] using hj)]
      exact sub_div _ _ _
    rw [Finset.sum_congr rfl hc, Finset.sum_sub_distrib]
    simp [ite_div]
  have htotal := (ht.add hp).add hr
  simp only [add_zero] at htotal
  refine Tendsto.congr' ?_ htotal
  filter_upwards [hlog] with n hn
  change Real.log (g n) = Real.log (1-u n) - a at hn
  rw [hn, hsum, eval_L, show (U b k).eval ((n:ℝ)⁻¹) = v n from rfl, eval_T, eval_T]
  ring
