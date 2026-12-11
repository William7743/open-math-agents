import OMAReductions.R_oeis_a365367_R1
import Mathlib

/-!
# A365367. Uniform finite-time return and a real / ternary obstruction

The unconditional block_return bound works for every positive start,
including all residue classes outside this step. A survivor prefix of
length k takes only two possible digits at each step. Two identical
prefixes force the starting values to agree modulo 3^k. This proves
the translated interval bound. Conversely every ternary word is realized,
so exactly 2^k starts survive on every block of 3^k positive integers
(exact_tail). The theorem uniform_return chooses k independently
of the location and length of the interval.

To study the remaining exceptional set, write u for the rounded
integer orbit. Any infinite survivor has signs σ with
3 u(j+1) = 5 u(j) + σ(j). The scaled half-unit intervals around
u(j) are nested. Their common point gives a geometric sequence
within 2/5 of the odd integers w(j) = (2 u(j) + σ(j))/3.
Equivalently, after halving, all fractional parts lie in [3/10,7/10].
An approximation to an odd center of quality 1/(2·5^c) forces
3^c to divide that center. Unrolling the signed recurrence then
produces a finite polynomial with c extra powers of three.

The two open inputs concern real center visits and the excess
divisibility of finite signed polynomials, respectively.
-/

namespace OMA.R_oeis_a365367_R1_H2_R2

open Finset OMA.S_oeis_a365367 OMA.R_oeis_a365367_R1

-- The rounded integer recurrence is also used in the modular refinements.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/14ce15f4bd5fa093507f63b078dc3e50242da2f3/reductions/oeis-a365367.R1.H2.R1.H1.R1.lean (via LTS Wiki)
theorem iterate_formula (g : ℕ → ℕ) (hg : ∀ a, g a = (5*a+1)/3) (n j : ℕ) :
    f^[j+1] (n : ℚ) = 5/3 * ((g^[j] n : ℕ) : ℚ) := by
  induction j with
  | zero => exact f_natCast n
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    generalize g^[j] n = y
    have hl : 6*g y ≤ 10*y+3 := by rw [hg]; omega
    have hr : 10*y+3 < 6*g y+6 := by rw [hg]; omega
    have hl' : 6 * (g y : ℚ) ≤ 10*y+3 := by exact_mod_cast hl
    have hr' : 10 * (y : ℚ)+3 < 6*g y+6 := by exact_mod_cast hr
    have he := f_floor (g y) (5/3 * (y:ℚ)) (by push_cast; linarith) (by push_cast; linarith)
    simpa only [Int.cast_natCast] using he

theorem return_of_zero (g : ℕ → ℕ) (hg : ∀ a, g a = (5*a+1)/3)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) (hd : 3 ∣ g^[j] n) :
    (f^[j+1] (n:ℚ)).den = 1 ∧ (n:ℚ) < f^[j+1] (n:ℚ) := by
  have hle (i : ℕ) : n ≤ g^[i] n := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => rw [Function.iterate_succ_apply', hg]; omega
  obtain ⟨b,hb⟩ := hd
  have h := hle j
  rw [hb] at h
  refine fin_int _ _ (5 * ↑b) ?_ (by omega)
  rw [iterate_formula g hg, hb]
  push_cast
  ring

theorem code_dvd (g : ℕ → ℕ) (hg : ∀ n, g n = (5*n+1)/3)
    {k a b : ℕ} (he : ∀ i < k, (g^[i] a)%3 = (g^[i] b)%3) :
    (3:ℤ)^k ∣ (b:ℤ) - a := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    have h := he 0 (by omega)
    simp only [Function.iterate_zero_apply] at h
    have eq : 5 * ((b:ℤ) - a) = 3 * ((g b:ℤ) - g a) := by rw [hg,hg]; omega
    have hd := ih (a:=g a) (b:=g b) fun i hi => by
      simpa only [Function.iterate_succ_apply] using he (i+1) (by omega)
    have aux : (3:ℤ)^(k+1) ∣ 5 * ((b:ℤ) - a) := by
      rw [eq, pow_succ']
      exact mul_dvd_mul_left _ hd
    exact (show IsCoprime (3:ℤ) 5 from ⟨2,-1,by norm_num⟩).pow_left
      |>.dvd_of_dvd_mul_left aux

/-- In any translated interval of length L, one ternary block and k bits
locate each start whose first k entries avoid zero modulo three. -/
theorem interval_bound (g : ℕ → ℕ) (hg : ∀ n, g n = (5*n+1)/3)
    (z L k : ℕ) (S : Finset ℕ)
    (hs : ∀ a ∈ S, z ≤ a ∧ a < z+L ∧ ∀ i < k, (g^[i] a)%3 ≠ 0) :
    S.card ≤ ((L-1) / 3^k + 1) * 2^k := by
  let code (a : ℕ) : ℕ × (Fin k → Bool) :=
    ((a-z)/3^k, fun i => decide ((g^[i.val] a)%3 = 1))
  have hc : S.card ≤ (range ((L-1) / 3^k + 1) ×ˢ (univ : Finset (Fin k → Bool))).card := by
    apply card_le_card_of_injOn code
    · intro a ha
      have h := hs a ha
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (by omega : a-z ≤ L-1))), mem_univ _⟩
    · intro a ha b hb h
      obtain ⟨ha₁,_,ha₂⟩ := hs a ha
      obtain ⟨hb₁,_,hb₂⟩ := hs b hb
      have he (i : ℕ) (hi : i < k) : (g^[i] a)%3 = (g^[i] b)%3 := by
        have hh := congrFun (congrArg Prod.snd h) (⟨i,hi⟩ : Fin k)
        simp only [code, decide_eq_decide] at hh
        have := ha₂ i hi
        have := hb₂ i hi
        omega
      have hd := code_dvd g hg he
      have hm : a-z ≡ b-z [MOD 3^k] := by
        rw [Nat.modEq_iff_dvd, Nat.cast_sub ha₁, Nat.cast_sub hb₁,
          sub_sub_sub_cancel_right, Nat.cast_pow, Nat.cast_ofNat]
        exact hd
      have hq : (a-z)/3^k = (b-z)/3^k := congrArg Prod.fst h
      have eq : a-z = b-z := by
        rw [← Nat.mod_add_div (a-z) (3^k), ← Nat.mod_add_div (b-z) (3^k), hq, hm]
      omega
  simpa [Fintype.card_fun] using hc

/-- A uniform density-zero bound, with k chosen before the interval position. -/
theorem sparse (g : ℕ → ℕ) (hg : ∀ n, g n = (5*n+1)/3) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ z L : ℕ, 3^k ≤ L → ∀ S : Finset ℕ,
      (∀ a ∈ S, z ≤ a ∧ a < z+L ∧ ∀ i < k, (g^[i] a)%3 ≠ 0) →
      (S.card : ℝ) < ε * L := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by positivity)
    (show (2:ℝ)/3 < 1 by norm_num)
  refine ⟨k, ?_⟩
  intro z L hL S hs
  have h := interval_bound g hg z L k S hs
  have hn : S.card * 3^k ≤ (2 * L) * 2^k := by
    have hh : ((L-1) / 3^k + 1) * 3^k ≤ 2 * L := by
      rw [add_mul, one_mul]
      have := Nat.div_mul_le_self (L-1) (3^k)
      omega
    exact (Nat.mul_le_mul_right _ h).trans (by
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ hh)
  have hr : (S.card : ℝ) * 3^k ≤ 2 * L * (2:ℝ)^k := by exact_mod_cast hn
  have hl : 0 < L := (show 0 < (3:ℕ)^k by positivity).trans_le hL
  rw [div_pow, div_lt_iff₀ (by positivity : (0:ℝ) < 3^k)] at hk
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ 3^k)
  linarith [mul_lt_mul_of_pos_left hk (by positivity : 0 < (L:ℝ))]

/-- Every length-k ternary itinerary occurs on every interval of 3^k starts. -/
theorem full_code (g : ℕ → ℕ) (hg : ∀ a, g a = (5*a+1)/3)
    (z k : ℕ) (d : Fin k → Fin 3) :
    ∃ a : Fin (3^k), ∀ i : Fin k, (g^[i.val] (z+a.val))%3 = (d i).val := by
  let E (a : Fin (3^k)) (i : Fin k) : Fin 3 :=
    ⟨(g^[i.val] (z+a.val))%3, Nat.mod_lt _ (by decide)⟩
  have inj : Function.Injective E := by
    intro a b he
    have h (i : ℕ) (hi : i < k) :
        (g^[i] (z+a.val))%3 = (g^[i] (z+b.val))%3 :=
      congrArg Fin.val (congrFun he ⟨i,hi⟩)
    have hd := code_dvd g hg h
    have hm : a.val ≡ b.val [MOD 3^k] := by
      rw [Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_ofNat]
      push_cast at hd
      rwa [add_sub_add_left_eq_sub] at hd
    exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt a.isLt,
      Nat.mod_eq_of_lt b.isLt] using hm)
  have sur : Function.Surjective E :=
    (Fintype.bijective_iff_injective_and_card E).mpr
      ⟨inj, by simp⟩ |>.2
  obtain ⟨a,ha⟩ := sur d
  exact ⟨a, fun i => congrArg Fin.val (congrFun ha i)⟩

theorem nonintegral {n : ℕ} (hn : n%3 ≠ 0) : ((5/3:ℚ) * n).den ≠ 1 := by
  intro h
  have he := (Rat.den_eq_one_iff _).mp h
  generalize ((5/3:ℚ) * n).num = a at he
  have eq : 3 * (a:ℚ) = 5 * n := by linarith
  have ei : 3 * a = 5 * (n:ℤ) := by exact_mod_cast eq
  omega

/-- The block bound is attained. Each binary word gives a different start. -/
theorem extremal_set (z k : ℕ) :
    ∃ S : Finset ℕ, S.card = 2^k ∧ ∀ n ∈ S, z ≤ n ∧ n < z+3^k ∧
      ∀ i < k, (f^[i+1] (n:ℚ)).den ≠ 1 := by
  let g (a : ℕ) := (5*a+1)/3
  have find (w : Fin k → Fin 2) := full_code g (fun _ => rfl) z k (fun i => (w i).succ)
  choose a ha using find
  let start (w : Fin k → Fin 2) : ℕ := z + (a w).val
  have hcode (w : Fin k → Fin 2) (i : Fin k) :
      (g^[i.val] (start w))%3 = (w i).val+1 := ha w i
  have inj : Function.Injective start := by
    intro v w h
    funext i
    have hv := hcode v i
    rw [h,hcode] at hv
    exact Fin.ext (by omega)
  refine ⟨univ.image start, ?_, ?_⟩
  · rw [card_image_of_injective _ inj]
    simp
  · intro n hn
    obtain ⟨w,_,rfl⟩ := mem_image.mp hn
    refine ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (a w).isLt _, ?_⟩
    intro i hi
    rw [iterate_formula g (fun _ => rfl)]
    apply nonintegral
    have := hcode w ⟨i,hi⟩
    simp only at this
    omega

/-- The expanding recurrence has a simultaneous real approximation at every time. -/
theorem shadow (u : ℕ → ℕ) (h0 : 1 ≤ u 0)
    (hu : ∀ j, 5 * u j ≤ 3 * u (j+1) + 1 ∧ 3 * u (j+1) ≤ 5 * u j + 1) :
    ∃ a : ℝ, 0 < a ∧ ∀ j, |a * (5/3:ℝ)^j - u j| ≤ 1/2 := by
  let l (j : ℕ) := ((u j : ℝ) - 1/2) / (5/3:ℝ)^j
  let r (j : ℕ) := ((u j : ℝ) + 1/2) / (5/3:ℝ)^j
  have pl (j : ℕ) : (0:ℝ) < (5/3:ℝ)^j := by positivity
  have hl : Monotone l := by
    apply monotone_nat_of_le_succ
    intro j
    have h : 5 * (u j : ℝ) ≤ 3 * u (j+1) + 1 := by exact_mod_cast (hu j).1
    unfold l
    rw [pow_succ, mul_comm ((5/3:ℝ)^j), ← div_div]
    exact div_le_div_of_nonneg_right (by norm_num; linarith) (pl j).le
  have hr : Antitone r := by
    apply antitone_nat_of_succ_le
    intro j
    have h : 3 * (u (j+1) : ℝ) ≤ 5 * u j + 1 := by exact_mod_cast (hu j).2
    unfold r
    rw [pow_succ, mul_comm ((5/3:ℝ)^j), ← div_div]
    exact div_le_div_of_nonneg_right (by norm_num; linarith) (pl j).le
  have nested (i j : ℕ) : l i ≤ r j := by
    have mid (k) : l k ≤ r k := div_le_div_of_nonneg_right (by linarith) (pl k).le
    rcases le_total i j with h | h
    · exact (hl h).trans (mid j)
    · exact (mid i).trans (hr h)
  let a := sSup (Set.range l)
  have lo (j) : l j ≤ a :=
    le_csSup (show BddAbove (Set.range l) from ⟨r 0, by rintro _ ⟨i,rfl⟩; exact nested i 0⟩)
      (Set.mem_range_self j)
  have hi (j) : a ≤ r j :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact nested i j)
  refine ⟨a, lt_of_lt_of_le ?_ (lo 0), ?_⟩
  · have h : (1:ℝ) ≤ u 0 := by exact_mod_cast h0
    simp only [l, pow_zero, div_one]
    linarith
  · intro j
    have ha := (div_le_iff₀ (pl j)).mp (lo j)
    have hb := (le_div_iff₀ (pl j)).mp (hi j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- An odd center cannot change to a different odd center at the next step
if the current approximation is sufficiently close. -/
theorem rigid {y : ℝ} {v w : ℤ} (hv : Odd v) (hw : Odd w)
    (h : |y - v| ≤ 1/10) (h' : |y * (5/3) - w| ≤ 2/5) :
    5 * v = 3 * w := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  obtain ⟨h₃,h₄⟩ := abs_le.mp h'
  have a : 5 * (v : ℝ) < 3 * (w : ℝ) + 2 := by linarith
  have b : 3 * (w : ℝ) < 5 * (v : ℝ) + 2 := by linarith
  have ai : 5 * v < 3 * w + 2 := by exact_mod_cast a
  have bi : 3 * w < 5 * v + 2 := by exact_mod_cast b
  obtain ⟨i,hi⟩ := hv
  obtain ⟨j,hj⟩ := hw
  omega

theorem center_dvd (x : ℝ) (w : ℕ → ℤ)
    (hw : ∀ i, Odd (w i) ∧ |x * (5/3:ℝ)^i - w i| ≤ 2/5)
    (c j : ℕ) (h : 2 * (5:ℝ)^c * |x * (5/3:ℝ)^j - w j| ≤ 1) :
    (3:ℤ)^c ∣ w j := by
  induction c generalizing j with
  | zero => simp
  | succ c ih =>
    rw [pow_succ] at h
    have hpow : (1:ℝ) ≤ 5^c := one_le_pow₀ (by norm_num)
    have hn : |x * (5/3:ℝ)^j - w j| ≤ 1/10 := by
      nlinarith [mul_le_mul_of_nonneg_right hpow (abs_nonneg (x * (5/3:ℝ)^j - w j))]
    have eq := rigid (hw j).1 (hw (j+1)).1 hn
      (by rw [mul_assoc, ← pow_succ]; exact (hw (j+1)).2)
    have er : (5:ℝ) * w j = 3 * w (j+1) := by exact_mod_cast eq
    have hs := ih (j+1) (by
      rw [show x * (5/3:ℝ)^(j+1) - w (j+1) =
          (x * (5/3:ℝ)^j - w j) * (5/3) by rw [pow_succ]; linarith,
        abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5/3)]
      linarith)
    have hd : (3:ℤ)^(c+1) ∣ 5 * w j := by
      rw [eq, pow_succ']
      exact mul_dvd_mul_left _ hs
    exact (show IsCoprime (3:ℤ) 5 from ⟨2,-1,by norm_num⟩).pow_left
      |>.dvd_of_dvd_mul_left hd

/-- Closed form for the signed correction polynomial after j steps. -/
theorem prefix_identity (u : ℕ → ℕ) (σ : ℕ → ℤ)
    (hs : ∀ i, 3 * (u (i+1) : ℤ) = 5 * u i + σ i) (j : ℕ) :
    (5:ℤ)^j * u 0 + (∑ i ∈ range j, 3^i * 5^(j-1-i) * σ i) = 3^j * u j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsum : (∑ i ∈ range j, (3:ℤ)^i * 5^(j+1-1-i) * σ i) =
        5 * (∑ i ∈ range j, (3:ℤ)^i * 5^(j-1-i) * σ i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show j+1-1-i = j-1-i+1 by omega, pow_succ]
      ring
    rw [sum_range_succ, hsum, show j+1-1-j = 0 by omega, pow_zero, pow_succ, pow_succ]
    linear_combination 5 * ih - (3:ℤ)^j * hs j

theorem odd_encoding {a b : ℕ} (he : ¬ 3 ∣ a) (hg : b = (5*a+1)/3) :
    ∃ s w : ℤ, (s = 1 ∨ s = -1) ∧ Odd w ∧
      3 * (b : ℤ) = 5 * a + s ∧ 3 * w = 2 * a + s ∧ 5 * w = 2 * b + s := by
  rcases (show a%3 = 1 ∨ a%3 = 2 by omega) with ha | ha
  · refine ⟨1, 2 * (↑(a/3) : ℤ) + 1, .inl rfl, ⟨↑(a/3),rfl⟩, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨-1, 2 * (↑(a/3) : ℤ) + 1, .inr rfl, ⟨↑(a/3),rfl⟩, ?_, ?_, ?_⟩ <;> omega

theorem odd_band {a : ℝ} {b : ℕ} {s w : ℤ} {j : ℕ}
    (hs : s = 1 ∨ s = -1) (hw : 5 * w = 2 * b + s)
    (h : |a * (5/3:ℝ)^(j+1) - b| ≤ 1/2) :
    |(2*a/3) * (5/3:ℝ)^j - w| ≤ 2/5 := by
  have he : 5 * (w:ℝ) = 2 * b + (s:ℝ) := by exact_mod_cast hw
  rw [pow_succ] at h
  obtain ⟨h1,h2⟩ := abs_le.mp h
  rcases hs with rfl | rfl <;> norm_num at he <;> apply abs_le.mpr <;>
    constructor <;> linarith

theorem prefix_dvd (u : ℕ → ℕ) (σ : ℕ → ℤ)
    (hs : ∀ i, 3 * (u (i+1) : ℤ) = 5 * u i + σ i) {j c : ℕ} {w : ℤ}
    (hw : 3 * w = 2 * u j + σ j) (hd : (3:ℤ)^c ∣ w) :
    (3:ℤ)^(j+c+1) ∣
      2 * (5^j * (u 0:ℤ) + ∑ i ∈ range j, 3^i * 5^(j-1-i) * σ i) + 3^j * σ j := by
  rw [prefix_identity u σ hs]
  obtain ⟨v,hv⟩ := hd
  refine ⟨v, ?_⟩
  rw [pow_succ, pow_add]
  rw [hv] at hw
  linear_combination -(3:ℤ)^j * hw

/-- Of any 3^k consecutive positive starts, at most 2^k have not reached a
larger integer by time k. The interval need not be aligned to a power of three. -/
theorem block_return (z k : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, 1 ≤ n ∧ z ≤ n ∧ n < z+3^k ∧
      ∀ m ≤ k, ¬ ((f^[m] (n:ℚ)).den = 1 ∧ (n:ℚ) < f^[m] (n:ℚ))) :
    S.card ≤ 2^k := by
  let g (a : ℕ) := (5*a+1)/3
  have hc := interval_bound g (fun _ => rfl) z (3^k) k S (by
    intro n hn
    obtain ⟨hn₀,hz,hb,hnk⟩ := hs n hn
    refine ⟨hz,hb,?_⟩
    intro i hi he
    exact hnk (i+1) (by omega)
      (return_of_zero g (fun _ => rfl) hn₀ i (Nat.dvd_of_mod_eq_zero he)))
  have hp : 0 < (3:ℕ)^k := by positivity
  simpa only [Nat.div_eq_of_lt (show 3^k-1 < (3:ℕ)^k by omega), zero_add, one_mul] using hc

/-- Uniformly over the position of the interval, all but an arbitrarily small
fraction of its positive starts reach a larger integer within a fixed time. -/
theorem uniform_return (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ z L : ℕ, 3^k ≤ L → ∀ S : Finset ℕ,
      (∀ n ∈ S, 1 ≤ n ∧ z ≤ n ∧ n < z+L ∧
        ∀ m ≤ k, ¬ ((f^[m] (n:ℚ)).den = 1 ∧ (n:ℚ) < f^[m] (n:ℚ))) →
      (S.card : ℝ) < ε * L := by
  let g (a : ℕ) := (5*a+1)/3
  obtain ⟨k,hk⟩ := sparse g (fun _ => rfl) ε hε
  refine ⟨k, fun z L hL S hs => hk z L hL S ?_⟩
  intro n hn
  obtain ⟨hn₀,hz,hb,hnk⟩ := hs n hn
  refine ⟨hz,hb,?_⟩
  intro i hi he
  exact hnk (i+1) (by omega)
    (return_of_zero g (fun _ => rfl) hn₀ i (Nat.dvd_of_mod_eq_zero he))

open scoped Classical

/-- Exact tail law on every translated block of consecutive positive starts. -/
theorem exact_tail (z k : ℕ) (hz : 1 ≤ z) :
    ((Ico z (z+3^k)).filter (fun n : ℕ => ∀ m ∈ range (k+1),
      ¬ ((f^[m] (n:ℚ)).den = 1 ∧ (n:ℚ) < f^[m] (n:ℚ)))).card = 2^k := by
  apply le_antisymm
  · apply block_return z k
    intro n hn
    simp only [mem_filter] at hn
    obtain ⟨hi, h⟩ := hn
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    exact ⟨hz.trans hl, hl, hr, fun m hm => h m (mem_range.mpr (by omega))⟩
  · obtain ⟨S, hS, hs⟩ := extremal_set z k
    rw [← hS]
    apply card_le_card
    intro n hn
    obtain ⟨hl,hr,h⟩ := hs n hn
    simp only [mem_filter]
    refine ⟨mem_Ico.mpr ⟨hl,hr⟩, ?_⟩
    intro m hm he
    have hh := mem_range.mp hm
    cases m with
    | zero => exact (lt_irrefl _ he.2)
    | succ i => exact h i (by omega) he.1

/-- Real input. A positive geometric progression confined within 2/5
of odd integers gets arbitrarily close to those centers. -/
def H1 : Prop :=
  ∀ x : ℝ, 0 < x → ∀ w : ℕ → ℤ,
    (∀ i, Odd (w i) ∧ |x * (5/3:ℝ)^i - w i| ≤ 2/5) →
    ∀ c : ℕ, ∃ j : ℕ, 2 * (5:ℝ)^c * |x * (5/3:ℝ)^j - w j| ≤ 1

/-- Arithmetic input. At a fixed start the excess ternary divisibility
of the finite signed polynomials is bounded uniformly in the degree. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n % 81 = 19 ∨ n % 81 = 22 ∨ n % 81 = 37 ∨ n % 81 = 40) →
    ∃ c : ℕ, ∀ j : ℕ, ∀ σ : ℕ → ℤ, (∀ i ≤ j, σ i = 1 ∨ σ i = -1) →
      ¬ (3:ℤ)^(j+c+1) ∣
        2 * (5^j * (n:ℤ) + ∑ i ∈ range j, 3^i * 5^(j-1-i) * σ i) + 3^j * σ j

theorem main : H1 → H2 → OMA.R_oeis_a365367_R1.H2 := by
  intro hreal hpoly n hn hr
  let g (a : ℕ) := (5*a+1)/3
  let u (j : ℕ) := g^[j] n
  have hu (j) : u (j+1) = (5*u j+1)/3 := Function.iterate_succ_apply' g j n
  by_contra hbad
  have hnz (j) : ¬ 3 ∣ u j := fun hd =>
    hbad ⟨j+1, return_of_zero g (fun _ => rfl) hn j hd⟩
  choose σ w hσ hw hstep h3 h5 using fun j => odd_encoding (hnz j) (hu j)
  obtain ⟨a,ha,hs⟩ := shadow u hn (by intro j; rw [hu]; omega)
  have band (j) : Odd (w j) ∧ |(2*a/3) * (5/3:ℝ)^j - w j| ≤ 2/5 :=
    ⟨hw j, odd_band (hσ j) (h5 j) (hs (j+1))⟩
  obtain ⟨c,hc⟩ := hpoly n hn hr
  obtain ⟨j,hj⟩ := hreal (2*a/3) (by positivity) w band c
  exact hc j σ (fun i _ => hσ i)
    (prefix_dvd u σ hstep (h3 j) (center_dvd _ w band c j hj))

end OMA.R_oeis_a365367_R1_H2_R2
