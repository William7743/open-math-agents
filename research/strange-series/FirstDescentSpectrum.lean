import OMAStatements.S_opg_strange_series
import Mathlib

/-!
# First-descent times in four Collatz residue classes

For r = 71, 103, 167, 231 modulo 256, this file characterizes the times k
at which arbitrarily large starts n in that class first drop below n.
In the ordinary Collatz clock they are floor(log₂(6^h))+1 for h ≥ 6,
with h ≥ 7 in the class 103. For example the first times are 16, 19,
21, 24 and 26, with 16 absent for 103.

The eight-shortcut-step prefixes and the odd-to-even corridor construction
adapt the method described by nixhound in LeftToSolve board note 1004761.
Tuning the terminal number of halvings puts the first crossing precisely,
and a bound on the additive error of an arbitrary trajectory proves necessity.
This auxiliary theorem does not settle universal descent.
-/

open Function

namespace StrangeSeriesPrefix

variable (f : ℕ → ℕ)
variable (h : ∀ n, 1 < n → f n = if n % 2 = 0 then n / 2 else 3 * n + 1)

include h

private theorem step (q a b c d : ℕ) (ha : a % 2 = 0) (hb : 1 < b)
    (hc : c = if b % 2 = 0 then a / 2 else 3 * a)
    (hd : d = if b % 2 = 0 then b / 2 else 3 * b + 1) :
    f (a * q + b) = c * q + d := by
  have hpar : (a * q + b) % 2 = b % 2 := by
    simp [Nat.add_mod, Nat.mul_mod a q, ha]
  rw [h _ (by omega), hpar]
  by_cases he : b % 2 = 0
  · simp [he] at hc hd ⊢
    have hmul : a * q = (a / 2 * q) * 2 := by
      have ha' : a = a / 2 * 2 := by omega
      calc
        a * q = (a / 2 * 2) * q := congrArg (· * q) ha'
        _ = (a / 2 * q) * 2 := by ring
    rw [hmul, hc, hd]
    omega
  · simp [he] at hc hd ⊢
    rw [hc, hd]
    ring

theorem residue71 (q : ℕ) :
    f^[14] (256 * q + 71) = 729 * q + 206 ∧
      ∀ j ≤ 14, 256 * q + 71 ≤ f^[j] (256 * q + 71) := by
  have h0 : f^[0] (256 * q + 71) = 256 * q + 71 := rfl
  have h1 : f^[1] (256 * q + 71) = 768 * q + 214 := by
    rw [Function.iterate_succ_apply', h0]
    exact step f h q 256 71 768 214 (by decide) (by decide) (by decide) (by decide)
  have h2 : f^[2] (256 * q + 71) = 384 * q + 107 := by
    rw [Function.iterate_succ_apply', h1]
    exact step f h q 768 214 384 107 (by decide) (by decide) (by decide) (by decide)
  have h3 : f^[3] (256 * q + 71) = 1152 * q + 322 := by
    rw [Function.iterate_succ_apply', h2]
    exact step f h q 384 107 1152 322 (by decide) (by decide) (by decide) (by decide)
  have h4 : f^[4] (256 * q + 71) = 576 * q + 161 := by
    rw [Function.iterate_succ_apply', h3]
    exact step f h q 1152 322 576 161 (by decide) (by decide) (by decide) (by decide)
  have h5 : f^[5] (256 * q + 71) = 1728 * q + 484 := by
    rw [Function.iterate_succ_apply', h4]
    exact step f h q 576 161 1728 484 (by decide) (by decide) (by decide) (by decide)
  have h6 : f^[6] (256 * q + 71) = 864 * q + 242 := by
    rw [Function.iterate_succ_apply', h5]
    exact step f h q 1728 484 864 242 (by decide) (by decide) (by decide) (by decide)
  have h7 : f^[7] (256 * q + 71) = 432 * q + 121 := by
    rw [Function.iterate_succ_apply', h6]
    exact step f h q 864 242 432 121 (by decide) (by decide) (by decide) (by decide)
  have h8 : f^[8] (256 * q + 71) = 1296 * q + 364 := by
    rw [Function.iterate_succ_apply', h7]
    exact step f h q 432 121 1296 364 (by decide) (by decide) (by decide) (by decide)
  have h9 : f^[9] (256 * q + 71) = 648 * q + 182 := by
    rw [Function.iterate_succ_apply', h8]
    exact step f h q 1296 364 648 182 (by decide) (by decide) (by decide) (by decide)
  have h10 : f^[10] (256 * q + 71) = 324 * q + 91 := by
    rw [Function.iterate_succ_apply', h9]
    exact step f h q 648 182 324 91 (by decide) (by decide) (by decide) (by decide)
  have h11 : f^[11] (256 * q + 71) = 972 * q + 274 := by
    rw [Function.iterate_succ_apply', h10]
    exact step f h q 324 91 972 274 (by decide) (by decide) (by decide) (by decide)
  have h12 : f^[12] (256 * q + 71) = 486 * q + 137 := by
    rw [Function.iterate_succ_apply', h11]
    exact step f h q 972 274 486 137 (by decide) (by decide) (by decide) (by decide)
  have h13 : f^[13] (256 * q + 71) = 1458 * q + 412 := by
    rw [Function.iterate_succ_apply', h12]
    exact step f h q 486 137 1458 412 (by decide) (by decide) (by decide) (by decide)
  have h14 : f^[14] (256 * q + 71) = 729 * q + 206 := by
    rw [Function.iterate_succ_apply', h13]
    exact step f h q 1458 412 729 206 (by decide) (by decide) (by decide) (by decide)
  refine ⟨h14, ?_⟩
  intro j hj
  interval_cases j <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] <;> omega

theorem residue103 (q : ℕ) :
    f^[15] (256 * q + 103) = 2187 * q + 890 ∧
      ∀ j ≤ 15, 256 * q + 103 ≤ f^[j] (256 * q + 103) := by
  have h0 : f^[0] (256 * q + 103) = 256 * q + 103 := rfl
  have h1 : f^[1] (256 * q + 103) = 768 * q + 310 := by
    rw [Function.iterate_succ_apply', h0]
    exact step f h q 256 103 768 310 (by decide) (by decide) (by decide) (by decide)
  have h2 : f^[2] (256 * q + 103) = 384 * q + 155 := by
    rw [Function.iterate_succ_apply', h1]
    exact step f h q 768 310 384 155 (by decide) (by decide) (by decide) (by decide)
  have h3 : f^[3] (256 * q + 103) = 1152 * q + 466 := by
    rw [Function.iterate_succ_apply', h2]
    exact step f h q 384 155 1152 466 (by decide) (by decide) (by decide) (by decide)
  have h4 : f^[4] (256 * q + 103) = 576 * q + 233 := by
    rw [Function.iterate_succ_apply', h3]
    exact step f h q 1152 466 576 233 (by decide) (by decide) (by decide) (by decide)
  have h5 : f^[5] (256 * q + 103) = 1728 * q + 700 := by
    rw [Function.iterate_succ_apply', h4]
    exact step f h q 576 233 1728 700 (by decide) (by decide) (by decide) (by decide)
  have h6 : f^[6] (256 * q + 103) = 864 * q + 350 := by
    rw [Function.iterate_succ_apply', h5]
    exact step f h q 1728 700 864 350 (by decide) (by decide) (by decide) (by decide)
  have h7 : f^[7] (256 * q + 103) = 432 * q + 175 := by
    rw [Function.iterate_succ_apply', h6]
    exact step f h q 864 350 432 175 (by decide) (by decide) (by decide) (by decide)
  have h8 : f^[8] (256 * q + 103) = 1296 * q + 526 := by
    rw [Function.iterate_succ_apply', h7]
    exact step f h q 432 175 1296 526 (by decide) (by decide) (by decide) (by decide)
  have h9 : f^[9] (256 * q + 103) = 648 * q + 263 := by
    rw [Function.iterate_succ_apply', h8]
    exact step f h q 1296 526 648 263 (by decide) (by decide) (by decide) (by decide)
  have h10 : f^[10] (256 * q + 103) = 1944 * q + 790 := by
    rw [Function.iterate_succ_apply', h9]
    exact step f h q 648 263 1944 790 (by decide) (by decide) (by decide) (by decide)
  have h11 : f^[11] (256 * q + 103) = 972 * q + 395 := by
    rw [Function.iterate_succ_apply', h10]
    exact step f h q 1944 790 972 395 (by decide) (by decide) (by decide) (by decide)
  have h12 : f^[12] (256 * q + 103) = 2916 * q + 1186 := by
    rw [Function.iterate_succ_apply', h11]
    exact step f h q 972 395 2916 1186 (by decide) (by decide) (by decide) (by decide)
  have h13 : f^[13] (256 * q + 103) = 1458 * q + 593 := by
    rw [Function.iterate_succ_apply', h12]
    exact step f h q 2916 1186 1458 593 (by decide) (by decide) (by decide) (by decide)
  have h14 : f^[14] (256 * q + 103) = 4374 * q + 1780 := by
    rw [Function.iterate_succ_apply', h13]
    exact step f h q 1458 593 4374 1780 (by decide) (by decide) (by decide) (by decide)
  have h15 : f^[15] (256 * q + 103) = 2187 * q + 890 := by
    rw [Function.iterate_succ_apply', h14]
    exact step f h q 4374 1780 2187 890 (by decide) (by decide) (by decide) (by decide)
  refine ⟨h15, ?_⟩
  intro j hj
  interval_cases j <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15] <;> omega

theorem residue167 (q : ℕ) :
    f^[14] (256 * q + 167) = 729 * q + 479 ∧
      ∀ j ≤ 14, 256 * q + 167 ≤ f^[j] (256 * q + 167) := by
  have h0 : f^[0] (256 * q + 167) = 256 * q + 167 := rfl
  have h1 : f^[1] (256 * q + 167) = 768 * q + 502 := by
    rw [Function.iterate_succ_apply', h0]
    exact step f h q 256 167 768 502 (by decide) (by decide) (by decide) (by decide)
  have h2 : f^[2] (256 * q + 167) = 384 * q + 251 := by
    rw [Function.iterate_succ_apply', h1]
    exact step f h q 768 502 384 251 (by decide) (by decide) (by decide) (by decide)
  have h3 : f^[3] (256 * q + 167) = 1152 * q + 754 := by
    rw [Function.iterate_succ_apply', h2]
    exact step f h q 384 251 1152 754 (by decide) (by decide) (by decide) (by decide)
  have h4 : f^[4] (256 * q + 167) = 576 * q + 377 := by
    rw [Function.iterate_succ_apply', h3]
    exact step f h q 1152 754 576 377 (by decide) (by decide) (by decide) (by decide)
  have h5 : f^[5] (256 * q + 167) = 1728 * q + 1132 := by
    rw [Function.iterate_succ_apply', h4]
    exact step f h q 576 377 1728 1132 (by decide) (by decide) (by decide) (by decide)
  have h6 : f^[6] (256 * q + 167) = 864 * q + 566 := by
    rw [Function.iterate_succ_apply', h5]
    exact step f h q 1728 1132 864 566 (by decide) (by decide) (by decide) (by decide)
  have h7 : f^[7] (256 * q + 167) = 432 * q + 283 := by
    rw [Function.iterate_succ_apply', h6]
    exact step f h q 864 566 432 283 (by decide) (by decide) (by decide) (by decide)
  have h8 : f^[8] (256 * q + 167) = 1296 * q + 850 := by
    rw [Function.iterate_succ_apply', h7]
    exact step f h q 432 283 1296 850 (by decide) (by decide) (by decide) (by decide)
  have h9 : f^[9] (256 * q + 167) = 648 * q + 425 := by
    rw [Function.iterate_succ_apply', h8]
    exact step f h q 1296 850 648 425 (by decide) (by decide) (by decide) (by decide)
  have h10 : f^[10] (256 * q + 167) = 1944 * q + 1276 := by
    rw [Function.iterate_succ_apply', h9]
    exact step f h q 648 425 1944 1276 (by decide) (by decide) (by decide) (by decide)
  have h11 : f^[11] (256 * q + 167) = 972 * q + 638 := by
    rw [Function.iterate_succ_apply', h10]
    exact step f h q 1944 1276 972 638 (by decide) (by decide) (by decide) (by decide)
  have h12 : f^[12] (256 * q + 167) = 486 * q + 319 := by
    rw [Function.iterate_succ_apply', h11]
    exact step f h q 972 638 486 319 (by decide) (by decide) (by decide) (by decide)
  have h13 : f^[13] (256 * q + 167) = 1458 * q + 958 := by
    rw [Function.iterate_succ_apply', h12]
    exact step f h q 486 319 1458 958 (by decide) (by decide) (by decide) (by decide)
  have h14 : f^[14] (256 * q + 167) = 729 * q + 479 := by
    rw [Function.iterate_succ_apply', h13]
    exact step f h q 1458 958 729 479 (by decide) (by decide) (by decide) (by decide)
  refine ⟨h14, ?_⟩
  intro j hj
  interval_cases j <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] <;> omega

theorem residue231 (q : ℕ) :
    f^[14] (256 * q + 231) = 729 * q + 661 ∧
      ∀ j ≤ 14, 256 * q + 231 ≤ f^[j] (256 * q + 231) := by
  have h0 : f^[0] (256 * q + 231) = 256 * q + 231 := rfl
  have h1 : f^[1] (256 * q + 231) = 768 * q + 694 := by
    rw [Function.iterate_succ_apply', h0]
    exact step f h q 256 231 768 694 (by decide) (by decide) (by decide) (by decide)
  have h2 : f^[2] (256 * q + 231) = 384 * q + 347 := by
    rw [Function.iterate_succ_apply', h1]
    exact step f h q 768 694 384 347 (by decide) (by decide) (by decide) (by decide)
  have h3 : f^[3] (256 * q + 231) = 1152 * q + 1042 := by
    rw [Function.iterate_succ_apply', h2]
    exact step f h q 384 347 1152 1042 (by decide) (by decide) (by decide) (by decide)
  have h4 : f^[4] (256 * q + 231) = 576 * q + 521 := by
    rw [Function.iterate_succ_apply', h3]
    exact step f h q 1152 1042 576 521 (by decide) (by decide) (by decide) (by decide)
  have h5 : f^[5] (256 * q + 231) = 1728 * q + 1564 := by
    rw [Function.iterate_succ_apply', h4]
    exact step f h q 576 521 1728 1564 (by decide) (by decide) (by decide) (by decide)
  have h6 : f^[6] (256 * q + 231) = 864 * q + 782 := by
    rw [Function.iterate_succ_apply', h5]
    exact step f h q 1728 1564 864 782 (by decide) (by decide) (by decide) (by decide)
  have h7 : f^[7] (256 * q + 231) = 432 * q + 391 := by
    rw [Function.iterate_succ_apply', h6]
    exact step f h q 864 782 432 391 (by decide) (by decide) (by decide) (by decide)
  have h8 : f^[8] (256 * q + 231) = 1296 * q + 1174 := by
    rw [Function.iterate_succ_apply', h7]
    exact step f h q 432 391 1296 1174 (by decide) (by decide) (by decide) (by decide)
  have h9 : f^[9] (256 * q + 231) = 648 * q + 587 := by
    rw [Function.iterate_succ_apply', h8]
    exact step f h q 1296 1174 648 587 (by decide) (by decide) (by decide) (by decide)
  have h10 : f^[10] (256 * q + 231) = 1944 * q + 1762 := by
    rw [Function.iterate_succ_apply', h9]
    exact step f h q 648 587 1944 1762 (by decide) (by decide) (by decide) (by decide)
  have h11 : f^[11] (256 * q + 231) = 972 * q + 881 := by
    rw [Function.iterate_succ_apply', h10]
    exact step f h q 1944 1762 972 881 (by decide) (by decide) (by decide) (by decide)
  have h12 : f^[12] (256 * q + 231) = 2916 * q + 2644 := by
    rw [Function.iterate_succ_apply', h11]
    exact step f h q 972 881 2916 2644 (by decide) (by decide) (by decide) (by decide)
  have h13 : f^[13] (256 * q + 231) = 1458 * q + 1322 := by
    rw [Function.iterate_succ_apply', h12]
    exact step f h q 2916 2644 1458 1322 (by decide) (by decide) (by decide) (by decide)
  have h14 : f^[14] (256 * q + 231) = 729 * q + 661 := by
    rw [Function.iterate_succ_apply', h13]
    exact step f h q 1458 1322 729 661 (by decide) (by decide) (by decide) (by decide)
  refine ⟨h14, ?_⟩
  intro j hj
  interval_cases j <;> simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14] <;> omega

end StrangeSeriesPrefix

open Function

theorem str_exists_large_dvd (A B L M : ℕ) (hA : A % 2 = 1) :
    ∃ q ≥ M, 2 ^ L ∣ A * q + B + 1 := by
  induction L with
  | zero => exact ⟨M, le_rfl, by simp⟩
  | succ L ih =>
    obtain ⟨q, hq, r, hr⟩ := ih
    rw [pow_succ]
    by_cases he : r % 2 = 0
    · refine ⟨q, hq, r / 2, ?_⟩
      have h : 2 * (r / 2) = r := by omega
      rw [mul_assoc, h, ← hr]
    · refine ⟨q + 2 ^ L, hq.trans (Nat.le_add_right q (2 ^ L)), (r + A) / 2, ?_⟩
      have h : 2 * ((r + A) / 2) = r + A := by omega
      rw [mul_assoc, h, Nat.mul_add (2 ^ L) r A, ← hr]
      ring

theorem str_le_iterate_of_dvd (f : ℕ → ℕ)
    (hf : ∀ n > 1, f n = if n % 2 = 0 then n / 2 else 3 * n + 1)
    (L x : ℕ) (hx : 1 < x) (hd : 2 ^ L ∣ x + 1)
    (k : ℕ) (hk : k ≤ 2 * L) : x ≤ f^[k] x := by
  induction L generalizing x k with
  | zero =>
    have hk0 : k = 0 := by omega
    simp [hk0]
  | succ L ih =>
    obtain ⟨t, ht⟩ := hd
    rw [pow_succ] at ht
    have ht' : x + 1 = 2 * (2 ^ L * t) := by rw [ht]; ring
    have hf1 : f x = 3 * x + 1 := by
      rw [hf x hx, if_neg (by omega)]
    have hf2 : f (f x) = (3 * x + 1) / 2 := by
      rw [hf1, hf _ (by omega), if_pos (by omega)]
    have hxy : x ≤ f (f x) := by rw [hf2]; omega
    have hdy : 2 ^ L ∣ f (f x) + 1 := by
      refine ⟨3 * t, ?_⟩
      rw [hf2, show 2 ^ L * (3 * t) = 3 * (2 ^ L * t) by ring]
      omega
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simpa [hf1] using (show x ≤ 3 * x + 1 by omega)
      | succ k =>
        rw [iterate_succ_apply, iterate_succ_apply]
        exact hxy.trans (ih _ (by omega) hdy k (by omega))

namespace OMA.S_opg_strange_series

private theorem odd_pair (f : ℕ → ℕ)
    (hf : ∀ n, 1 < n → f n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (a : ℕ) (ha : 2 ≤ a) : f (f (2 * a - 1)) = 3 * a - 1 := by
  have hodd : (2 * a - 1) % 2 = 1 := by omega
  rw [hf (2 * a - 1) (by omega), if_pos hodd]
  have hvalue : 3 * (2 * a - 1) + 1 = 2 * (3 * a - 1) := by omega
  rw [hvalue, hf _ (by omega), if_neg (by omega)]
  omega

theorem iterate_ascent (f : ℕ → ℕ)
    (hf : ∀ n, 1 < n → f n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (L u : ℕ) (hu : 4 ≤ u) :
    f^[2 * L] (2^L * u - 1) = 3^L * u - 1 := by
  induction L generalizing u with
  | zero => simp
  | succ L ih =>
      have hp : 0 < (2 : ℕ)^L := pow_pos (by decide) _
      have ha : 2 ≤ 2^L * u := by nlinarith
      have hinput : 2^(L+1) * u = 2 * (2^L * u) := by ring
      have hmid : 3 * (2^L * u) = 2^L * (3 * u) := by ring
      have hout : 3^L * (3 * u) = 3^(L+1) * u := by ring
      rw [show 2 * (L + 1) = (2 * L + 1) + 1 by omega,
        Function.iterate_succ_apply, Function.iterate_succ_apply, hinput,
        odd_pair f hf _ ha, hmid, ih (3 * u) (by omega), hout]

theorem iterate_descent_prefix (f : ℕ → ℕ)
    (hf : ∀ n, 1 < n → f n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (D v : ℕ) (hv : 2 ≤ v) (j : ℕ) (hj : j ≤ D) :
    f^[j] (2^D * v) = 2^(D-j) * v := by
  induction j generalizing D with
  | zero => simp
  | succ j ih =>
      cases D with
      | zero => omega
      | succ D =>
          have hp : 0 < (2 : ℕ)^D := pow_pos (by decide) _
          have ha : 1 < 2 * (2^D * v) := by nlinarith
          have hinput : 2^(D+1) * v = 2 * (2^D * v) := by ring
          rw [Function.iterate_succ_apply, hinput, hf _ ha, if_neg (by omega),
            show 2 * (2^D * v) / 2 = 2^D * v by omega, ih D (by omega)]
          rw [show D + 1 - (j + 1) = D - j by omega]

theorem iterate_descent_prefix_ge (f : ℕ → ℕ)
    (hf : ∀ n, 1 < n → f n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (D v : ℕ) (hv : 2 ≤ v) (j : ℕ) (hj : j < D) :
    2 * v ≤ f^[j] (2^D * v) := by
  rw [iterate_descent_prefix f hf D v hv j (Nat.le_of_lt hj)]
  apply Nat.mul_le_mul_right
  have hpos : 0 < D - j := by omega
  rw [show D - j = (D - j - 1) + 1 by omega, pow_succ]
  have hp : 0 < (2 : ℕ)^(D - j - 1) := pow_pos (by decide) _
  omega

theorem iterate_descent (f : ℕ → ℕ)
    (hf : ∀ n, 1 < n → f n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (D v : ℕ) (hv : 2 ≤ v) : f^[D] (2^D * v) = v := by
  simpa using iterate_descent_prefix f hf D v hv D le_rfl

theorem iterate_ascent_descent (f : ℕ → ℕ)
    (hf : ∀ n, 1 < n → f n = if n % 2 = 1 then 3 * n + 1 else n / 2)
    (L D u v : ℕ) (hu : 4 ≤ u) (hv : 2 ≤ v)
    (h : 3^L * u - 1 = 2^D * v) :
    f^[2 * L + D] (2^L * u - 1) = v := by
  rw [Nat.add_comm, Function.iterate_add_apply, iterate_ascent f hf _ _ hu,
    h, iterate_descent f hf _ _ hv]

end OMA.S_opg_strange_series

theorem str_exists_cross_threshold (A B r L d : ℕ) (hr : 0 < r)
    (hlo : 256 * 2 ^ L * 2 ^ d < 3 ^ L * A)
    (hhi : 3 ^ L * A < 256 * 2 ^ L * 2 ^ (d + 1)) :
    ∃ M : ℕ, ∀ q u v : ℕ, M ≤ q →
      A * q + B + 1 = 2 ^ L * u → 3 ^ L * u = 2 ^ (d + 1) * v + 1 →
      v < 256 * q + r ∧ 256 * q + r ≤ 2 * v := by
  let p : ℕ := 2 ^ L * 2 ^ (d + 1)
  let c : ℕ := 3 ^ L * A
  let b : ℕ := 3 ^ L * (B + 1)
  let t : ℕ := 2 ^ L
  have hUpper : c + 1 ≤ 256 * p := by
    have h : c < 256 * p := by simpa only [p, c, mul_assoc] using hhi
    omega
  have hLower : 256 * p + 1 ≤ 2 * c := by
    have he : 256 * p = 2 * (256 * 2 ^ L * 2 ^ d) := by
      dsimp [p]
      rw [pow_succ]
      ring
    rw [he]
    dsimp [c]
    omega
  refine ⟨max (b + 1) (p * r + 2 * t), ?_⟩
  intro q u v hq hqu huv
  have hqb : b + 1 ≤ q := (le_max_left _ _).trans hq
  have hqr : p * r + 2 * t ≤ q := (le_max_right _ _).trans hq
  have he : p * v + t = c * q + b := by
    calc
      p * v + t = 2 ^ L * (2 ^ (d + 1) * v + 1) := by dsimp [p, t]; ring
      _ = 2 ^ L * (3 ^ L * u) := by rw [huv]
      _ = 3 ^ L * (2 ^ L * u) := by ring
      _ = 3 ^ L * (A * q + B + 1) := by rw [hqu]
      _ = c * q + b := by dsimp [c, b]; ring
  have hUpperQ := Nat.mul_le_mul_right q hUpper
  have hLowerQ := Nat.mul_le_mul_right q hLower
  have hp0 : 0 < p := by dsimp [p]; positivity
  constructor
  · by_contra hn
    have hp := Nat.mul_le_mul_left p (show 256 * q + r ≤ v by omega)
    have hpr := Nat.mul_pos hp0 hr
    nlinarith only [he, hp, hqb, hUpperQ, hpr]
  · by_contra hn
    have hs := Nat.mul_le_mul_left p (show 2 * v + 1 ≤ 256 * q + r by omega)
    nlinarith only [he, hs, hqr, hLowerQ, hp0]

namespace StrangeSeriesLift

theorem exists_lift (A B L D M : ℕ) (hA : Odd A) :
    ∃ q ≥ M, ∃ u v : ℕ, 4 ≤ u ∧ 2 ≤ v ∧
      A * q + B + 1 = 2 ^ L * u ∧ 3 ^ L * u = 2 ^ D * v + 1 := by
  let m : ℕ := 2 ^ (L + (D + 1))
  have hm : 0 < m := by dsimp [m]; positivity
  have : NeZero m := ⟨hm.ne'⟩
  have haPos : 0 < A := by obtain ⟨k, hk⟩ := hA; omega
  have hl : 0 < (2 : ℕ) ^ L := by positivity
  have ht : 0 < (3 : ℕ) ^ L := by positivity
  have hpow : m = 2 ^ L * (2 ^ D * 2) := by simp [m, pow_add, pow_succ]
  have hlt : 2 ^ L < m := by
    rw [hpow]
    have hd : 0 < (2 : ℕ) ^ D := by positivity
    nlinarith
  have ho : Odd ((3 : ℕ) ^ L * A) :=
    (show Odd (3 : ℕ) by decide).pow.mul hA
  have hcop : Nat.Coprime (3 ^ L * A) m :=
    ho.coprime_two_right.pow_right _
  let a := ZMod.unitOfCoprime _ hcop
  let c : ZMod m := (2 ^ L : ℕ)
  let b : ZMod m := (3 ^ L * (B + 1) : ℕ)
  let z : ZMod m := ↑a⁻¹ * (c - b)
  let q := z.val + m * (M + 4)
  have hqZ : (q : ZMod m) = z := by
    simp [q]
  have hz : (↑a : ZMod m) * z + b = c := by
    simp [z, ← mul_assoc, Units.mul_inv]
  let n := A * q + B + 1
  let w := 3 ^ L * n
  have hwZ : (w : ZMod m) = (↑(2 ^ L : ℕ) : ZMod m) := by
    calc
      (w : ZMod m) = (↑a : ZMod m) * (q : ZMod m) + b := by
        simp only [w, n, a, b, ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_mul]
        ring
      _ = c := hqZ ▸ hz
  have hwMod : w % m = 2 ^ L := by
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] using congrArg ZMod.val hwZ
  let k := w / m
  have hw : w = 2 ^ L + m * k := by
    simpa only [hwMod] using (Nat.mod_add_div w m).symm
  have hwd : 2 ^ L ∣ w := by
    refine ⟨1 + (2 ^ D * 2) * k, ?_⟩
    rw [hw, hpow]
    ring
  have hcop' : Nat.Coprime (2 ^ L) (3 ^ L) := by
    exact ((show Nat.Coprime 2 3 by decide).pow L L)
  obtain ⟨u, hu⟩ := hcop'.dvd_of_dvd_mul_left hwd
  have hu' : 3 ^ L * u = 2 ^ D * (2 * k) + 1 := by
    apply Nat.eq_of_mul_eq_mul_left hl
    calc
      2 ^ L * (3 ^ L * u) = w := by simp only [w, hu]; ring
      _ = 2 ^ L * (2 ^ D * (2 * k) + 1) := by rw [hw, hpow]; ring
  have hqm : M + 4 ≤ q := by
    exact (Nat.le_mul_of_pos_left _ hm).trans (Nat.le_add_left _ _)
  have hq4 : m * 4 ≤ q := by
    exact (Nat.mul_le_mul_left m (by omega)).trans (Nat.le_add_left _ _)
  have hqn : q ≤ n := by
    exact (Nat.le_mul_of_pos_left _ haPos).trans (by dsimp [n]; omega)
  have hnu : 4 ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ hl
    rw [← hu]
    exact (Nat.mul_le_mul_right 4 hlt.le).trans (hq4.trans hqn)
  have hwbig : m ≤ w := by
    have hm4 : m ≤ m * 4 := Nat.le_mul_of_pos_right _ (by decide)
    exact hm4.trans (hq4.trans (hqn.trans (Nat.le_mul_of_pos_left _ ht)))
  have hk : 1 ≤ k := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    simpa using hwbig
  exact ⟨q, by omega, u, 2 * k, hnu, by omega, hu, hu'⟩


end StrangeSeriesLift

namespace StrangeSeriesPrefix

/-- The exponent of the first power of two above the normalized threshold. -/
def thresholdD (s L : ℕ) : ℕ :=
  Nat.log 2 (3 ^ (s + L)) + 1 - (8 + L)

theorem thresholdBounds (s L : ℕ) (hs : s = 6 ∨ s = 7) :
    1 ≤ thresholdD s L ∧
    256 * 2 ^ L * 2 ^ (thresholdD s L - 1) < 3 ^ (s + L) ∧
    3 ^ (s + L) < 256 * 2 ^ L * 2 ^ thresholdD s L ∧
    let K := 8 + s + 2 * L + thresholdD s L
    2 ^ (K - 1) < 6 ^ (s + L) ∧
    6 ^ (s + L) < 2 ^ K ∧ K = Nat.log 2 (6 ^ (s + L)) + 1 := by
  have hbase : 2 ^ (8 + L) < 3 ^ (s + L) := by
    induction L with
    | zero => rcases hs with rfl | rfl <;> decide
    | succ L ih =>
      simp only [Nat.add_succ, pow_succ]
      omega
  have hlog : 8 + L ≤ Nat.log 2 (3 ^ (s + L)) :=
    Nat.le_log_of_pow_le (by decide) hbase.le
  have hodd : 3 ^ (s + L) % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have heven : 2 ^ Nat.log 2 (3 ^ (s + L)) % 2 = 0 := by
    have hsplit : Nat.log 2 (3 ^ (s + L)) =
        (Nat.log 2 (3 ^ (s + L)) - 1) + 1 := by omega
    rw [hsplit, pow_succ]
    omega
  have hlo : 2 ^ Nat.log 2 (3 ^ (s + L)) < 3 ^ (s + L) := by
    have hle := Nat.pow_log_le_self 2 (x := 3 ^ (s + L)) (by positivity)
    by_contra! he
    have heq := le_antisymm hle he
    rw [heq] at heven
    omega
  have hhi := Nat.lt_pow_succ_log_self (b := 2) (by decide) (3 ^ (s + L))
  have hd : 1 ≤ thresholdD s L := by unfold thresholdD; omega
  have hshift : 8 + L + thresholdD s L - 1 = Nat.log 2 (3 ^ (s + L)) := by
    unfold thresholdD
    omega
  have hshift' : 8 + L + thresholdD s L = Nat.log 2 (3 ^ (s + L)) + 1 := by
    unfold thresholdD
    omega
  have hnormlo : 256 * 2 ^ L * 2 ^ (thresholdD s L - 1) < 3 ^ (s + L) := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add, ← pow_add,
      show 8 + L + (thresholdD s L - 1) = 8 + L + thresholdD s L - 1 by omega,
      hshift]
    exact hlo
  have hnormhi : 3 ^ (s + L) < 256 * 2 ^ L * 2 ^ thresholdD s L := by
    rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add, ← pow_add, hshift']
    exact hhi
  refine ⟨hd, hnormlo, hnormhi, ?_⟩
  let K := 8 + s + 2 * L + thresholdD s L
  change 2 ^ (K - 1) < 6 ^ (s + L) ∧
    6 ^ (s + L) < 2 ^ K ∧ K = Nat.log 2 (6 ^ (s + L)) + 1
  have hklo : 2 ^ (K - 1) < 6 ^ (s + L) := calc
    2 ^ (K - 1) = 2 ^ (s + L) * (256 * 2 ^ L * 2 ^ (thresholdD s L - 1)) := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      dsimp [K]
      omega
    _ < 2 ^ (s + L) * 3 ^ (s + L) := Nat.mul_lt_mul_of_pos_left hnormlo (by positivity)
    _ = 6 ^ (s + L) := by rw [← mul_pow]; rfl
  have hkhi : 6 ^ (s + L) < 2 ^ K := calc
    6 ^ (s + L) = 2 ^ (s + L) * 3 ^ (s + L) := by rw [← mul_pow]; rfl
    _ < 2 ^ (s + L) * (256 * 2 ^ L * 2 ^ thresholdD s L) :=
      Nat.mul_lt_mul_of_pos_left hnormhi (by positivity)
    _ = 2 ^ K := by
      rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      dsimp [K]
      omega
  refine ⟨hklo, hkhi, ?_⟩
  have hkl := Nat.le_log_of_pow_le (by decide : 1 < 2) hklo.le
  have hkr := Nat.log_lt_of_lt_pow (b := 2) (by positivity) hkhi
  have hkpos : 1 ≤ K := by dsimp [K]; omega
  omega

theorem thresholdExponentUnique (s L K : ℕ)
    (hlo : 2 ^ (K - 1) < 6 ^ (s + L)) (hhi : 6 ^ (s + L) < 2 ^ K) :
    K = Nat.log 2 (6 ^ (s + L)) + 1 := by
  have hk : 1 ≤ K := by
    by_contra! h
    have he : K = 0 := by omega
    have hpos : 0 < (6 : ℕ) ^ (s + L) := by positivity
    simp only [he, pow_zero] at hhi
    omega
  have hkl := Nat.le_log_of_pow_le (by decide : 1 < 2) hlo.le
  have hkr := Nat.log_lt_of_lt_pow (b := 2) (by positivity) hhi
  omega

end StrangeSeriesPrefix

open Function

namespace StrangeSeriesPrefix

variable (f : ℕ → ℕ)
variable (h : ∀ n, 1 < n → f n = if n % 2 = 0 then n / 2 else 3 * n + 1)

include h

private theorem stepLower {m x : ℕ} (hm : 1 < m) (hx : 2 * m ≤ x) :
    m ≤ f x := by
  rw [h x (by omega)]
  split <;> omega

theorem minimum71 (q j : ℕ) (hj : j < 16) :
    256 * q + 71 ≤ f^[j] (256 * q + 71) := by
  obtain ⟨hvalue, hprefix⟩ := residue71 f h q
  by_cases hjprefix : j ≤ 14
  · exact hprefix j hjprefix
  ·
    have h15 : (256 * q + 71) ≤ f^[15] (256 * q + 71) := by
      rw [Function.iterate_succ_apply', hvalue]
      exact stepLower f h (by omega) (by omega)
    interval_cases j
    assumption

theorem minimum103 (q j : ℕ) (hj : j < 19) :
    256 * q + 103 ≤ f^[j] (256 * q + 103) := by
  obtain ⟨hvalue, hprefix⟩ := residue103 f h q
  by_cases hjprefix : j ≤ 15
  · exact hprefix j hjprefix
  ·
    have h16 : 4 * (256 * q + 103) ≤ f^[16] (256 * q + 103) := by
      rw [Function.iterate_succ_apply', hvalue]
      exact stepLower f h (by omega) (by omega)
    have h17 : 2 * (256 * q + 103) ≤ f^[17] (256 * q + 103) := by
      rw [Function.iterate_succ_apply']
      exact stepLower f h (by omega) (by omega)
    have h18 : (256 * q + 103) ≤ f^[18] (256 * q + 103) := by
      rw [Function.iterate_succ_apply']
      exact stepLower f h (by omega) (by omega)
    interval_cases j <;> omega

theorem minimum167 (q j : ℕ) (hj : j < 16) :
    256 * q + 167 ≤ f^[j] (256 * q + 167) := by
  obtain ⟨hvalue, hprefix⟩ := residue167 f h q
  by_cases hjprefix : j ≤ 14
  · exact hprefix j hjprefix
  ·
    have h15 : (256 * q + 167) ≤ f^[15] (256 * q + 167) := by
      rw [Function.iterate_succ_apply', hvalue]
      exact stepLower f h (by omega) (by omega)
    interval_cases j
    assumption

theorem minimum231 (q j : ℕ) (hj : j < 16) :
    256 * q + 231 ≤ f^[j] (256 * q + 231) := by
  obtain ⟨hvalue, hprefix⟩ := residue231 f h q
  by_cases hjprefix : j ≤ 14
  · exact hprefix j hjprefix
  ·
    have h15 : (256 * q + 231) ≤ f^[15] (256 * q + 231) := by
      rw [Function.iterate_succ_apply', hvalue]
      exact stepLower f h (by omega) (by omega)
    interval_cases j
    assumption

theorem minimum (r q j : ℕ) (hr : r = 71 ∨ r = 103 ∨ r = 167 ∨ r = 231)
    (hj : j < (if r = 103 then 19 else 16)) :
    256 * q + r ≤ f^[j] (256 * q + r) := by
  rcases hr with rfl | rfl | rfl | rfl
  · exact minimum71 f h q j (by simpa using hj)
  · exact minimum103 f h q j (by simpa using hj)
  · exact minimum167 f h q j (by simpa using hj)
  · exact minimum231 f h q j (by simpa using hj)

end StrangeSeriesPrefix

namespace OMA.S_opg_strange_series

def oddUpdates (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => oddUpdates n j + if (f^[j] n) % 2 = 1 then 1 else 0

theorem oddUpdates_le (n j : ℕ) : oddUpdates n j ≤ j := by
  induction j with
  | zero => simp [oddUpdates]
  | succ j ih =>
    simp only [oddUpdates]
    split <;> omega

theorem scaled_iterate_bounds (n j : ℕ)
    (hp : ∀ i < j, 1 < f^[i] n) :
    6 ^ oddUpdates n j * n ≤ 2 ^ j * f^[j] n ∧
      2 ^ j * f^[j] n + 2 ^ j ≤ 6 ^ oddUpdates n j * n + 6 ^ j := by
  induction j with
  | zero => simp [oddUpdates]
  | succ j ih =>
    obtain ⟨hl, hu⟩ := ih (fun i hi => hp i (by omega))
    have hne : f^[j] n ≠ 1 := by have := hp j (by omega); omega
    have h26 : 2 ^ j ≤ 6 ^ j := Nat.pow_le_pow_left (by decide) j
    simp only [Function.iterate_succ_apply', oddUpdates]
    by_cases ho : (f^[j] n) % 2 = 1
    · rw [if_pos ho, f, if_neg hne, if_pos ho]
      simp only [pow_succ]
      have hs : 2 ^ j * 2 * (3 * f^[j] n + 1) =
          6 * (2 ^ j * f^[j] n) + 2 * 2 ^ j := by ring
      have ha : 6 ^ oddUpdates n j * 6 * n =
          6 * (6 ^ oddUpdates n j * n) := by ring
      rw [hs, ha]
      constructor <;> omega
    · rw [if_neg ho, Nat.add_zero, f, if_neg hne, if_neg ho]
      have he : 2 * ((f^[j] n) / 2) = f^[j] n := by omega
      rw [pow_succ 2 j, mul_assoc, he]
      constructor
      · exact hl
      · rw [pow_succ]
        omega

theorem firstDescent_oddUpdates_bounds (n k : ℕ) (hk : 0 < k)
    (hn : 6 ^ k < n)
    (hp : ∀ i < k, n ≤ f^[i] n)
    (hd : f^[k] n < n) :
    oddUpdates n k ≤ k ∧ 2 ^ (k - 1) ≤ 6 ^ oddUpdates n k ∧
      6 ^ oddUpdates n k < 2 ^ k := by
  have hn1 : 1 < n := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hn
  have hp' : ∀ i < k, 1 < f^[i] n := fun i hi => lt_of_lt_of_le hn1 (hp i hi)
  obtain ⟨hl, _⟩ := scaled_iterate_bounds n k hp'
  refine ⟨oddUpdates_le n k, ?_, ?_⟩
  · cases k with
    | zero => omega
    | succ j =>
      obtain ⟨_, hu⟩ := scaled_iterate_bounds n j (fun i hi => hp' i (by omega))
      change 2 ^ j ≤ 6 ^ oddUpdates n (j + 1)
      have hb : 2 ^ j ≤ 6 ^ oddUpdates n j := by
        by_contra! hab
        have hmul := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hab)
        have hpre := Nat.mul_le_mul_left (2 ^ j) (hp j (by omega))
        rw [pow_succ 6 j] at hn
        change (6 ^ oddUpdates n j + 1) * n ≤ 2 ^ j * n at hmul
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hadd : 6 ^ oddUpdates n j * n + n ≤ 6 ^ oddUpdates n j * n + 6 ^ j :=
          (hmul.trans hpre).trans ((Nat.le_add_right _ _).trans hu)
        have hsmall : 6 ^ j < n := by omega
        exact (not_le_of_gt hsmall) (Nat.le_of_add_le_add_left hadd)
      exact hb.trans (Nat.pow_le_pow_right (by decide) (by simp [oddUpdates]))
  · have hm := Nat.mul_lt_mul_of_pos_left hd (by positivity : 0 < 2 ^ k)
    exact Nat.lt_of_mul_lt_mul_right (hl.trans_lt hm)

theorem firstDescent_oddUpdates_bounds_of_one_lt (n k : ℕ) (hk : 1 < k)
    (hn : 6 ^ k < n)
    (hp : ∀ i < k, n ≤ f^[i] n)
    (hd : f^[k] n < n) :
    0 < oddUpdates n k ∧ oddUpdates n k ≤ k ∧ 2 ^ (k - 1) < 6 ^ oddUpdates n k ∧
      6 ^ oddUpdates n k < 2 ^ k := by
  obtain ⟨hh, hlo, hhi⟩ := firstDescent_oddUpdates_bounds n k (by omega) hn hp hd
  have hk' : 0 < k - 1 := by omega
  have htwo : 2 ≤ 2 ^ (k - 1) := by
    calc
      2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) hk'
  have hp' : 0 < oddUpdates n k := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hlo
    omega
  refine ⟨hp', hh, lt_of_le_of_ne hlo ?_, hhi⟩
  intro heq
  have hdvd : 3 ∣ 6 ^ oddUpdates n k := dvd_pow (by decide : 3 ∣ 6) (by omega)
  rw [← heq] at hdvd
  exact (by decide : ¬ 3 ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow hdvd)

end OMA.S_opg_strange_series

namespace StrangeSeriesSpectrum

open OMA.S_opg_strange_series Function StrangeSeriesPrefix

private lemma usualOdd (n : ℕ) (h : 1 < n) :
    f n = if n % 2 = 1 then 3*n+1 else n/2 := by simp [f, show n ≠ 1 by omega]

private lemma usualEven (n : ℕ) (h : 1 < n) :
    f n = if n % 2 = 0 then n/2 else 3*n+1 := by
  rw [usualOdd n h]
  split_ifs <;> omega

/-- A first descent uses the ordinary Collatz clock, counting an odd update and the
subsequent halving as two steps. -/
def FirstDrop (n k : ℕ) : Prop :=
  f^[k] n < n ∧ ∀ j < k, n ≤ f^[j] n

private theorem realize (s r B L M : ℕ) (hs : s = 6 ∨ s = 7) (hr : 1 < r)
    (hp : ∀ q : ℕ, f^[8+s] (256*q+r) = 3^s*q+B ∧
      ∀ j ≤ 8+s, 256*q+r ≤ f^[j] (256*q+r)) :
    ∃ q ≥ M, FirstDrop (256*q+r) (Nat.log 2 (6^(s+L))+1) := by
  obtain ⟨hD, lo, hi, _, _, hK⟩ := thresholdBounds s L hs
  let d := thresholdD s L - 1
  have heD : thresholdD s L = d+1 := by dsimp [d]; omega
  have hmul : 3^(s+L) = 3^L*3^s := by rw [Nat.add_comm, pow_add]
  obtain ⟨m, hm⟩ := str_exists_cross_threshold (3^s) B r L d (by omega)
    (by simpa only [← hmul, d] using lo) (by simpa only [← hmul, ← heD] using hi)
  obtain ⟨q, hq, u, v, hu, hv, hx, hy⟩ :=
    StrangeSeriesLift.exists_lift (3^s) B L (d+1) (max M m) ((by decide : Odd 3).pow)
  obtain ⟨hvlt, h2v⟩ := hm q u v ((le_max_right M m).trans hq) hx hy
  let n := 256*q+r
  let x := 3^s*q+B
  have hp' : f^[8+s] n = x := (hp q).1
  have hnx : n ≤ x := hp' ▸ (hp q).2 _ le_rfl
  have hx' : x = 2^L*u-1 := by dsimp [x]; omega
  have hdvd : 2^L ∣ x+1 := ⟨u,hx⟩
  have hxgt : 1 < x := (show 1 < n by dsimp [n]; omega).trans_le hnx
  have htop : f^[2*L] x = 2^(d+1)*v := by
    rw [hx', iterate_ascent f usualOdd L u hu]
    omega
  have htop' : f^[(8+s)+2*L] n = 2^(d+1)*v := by
    rw [add_comm (8+s), iterate_add_apply, hp', htop]
  refine ⟨q,(le_max_left M m).trans hq,?_⟩
  rw [← hK, heD]
  constructor
  · rw [add_comm (8+s+2*L), iterate_add_apply, htop', iterate_descent f usualOdd _ _ hv]
    exact hvlt
  · intro j hj
    by_cases hp0 : j ≤ 8+s
    · exact (hp q).2 j hp0
    by_cases hp1 : j ≤ 8+s+2*L
    · have he : j = (j-(8+s))+(8+s) := by omega
      rw [he, iterate_add_apply, hp']
      exact hnx.trans (str_le_iterate_of_dvd f usualEven L x hxgt hdvd _ (by omega))
    · let i := j-(8+s+2*L)
      have hi : i < d+1 := by dsimp [i]; omega
      have he : j = i+(8+s+2*L) := by dsimp [i]; omega
      rw [he, iterate_add_apply, htop', iterate_descent_prefix f usualOdd _ _ hv i hi.le]
      have hpow : 2 ≤ (2:ℕ)^(d+1-i) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ d+1-i by omega)
      exact h2v.trans (Nat.mul_le_mul_right v hpow)

/-- For each of the four requested residues, every parameter h above its residue-specific minimum
gives the exact first descent time of arbitrarily large members of that class. -/
theorem realize_spectrum (r h M : ℕ) (hr : r ∈ ([71,103,167,231] : List ℕ)) (hh : (if r=103 then 7 else 6) ≤ h) :
    ∃ n ≥ M, n % 256 = r ∧ FirstDrop n (Nat.log 2 (6^h)+1) := by
  have family (s B : ℕ) (hs : s=6 ∨ s=7) (hsh : s ≤ h) (hr1 : 1<r) (hr2 : r<256)
      (hp : ∀ q : ℕ, f^[8+s] (256*q+r) = 3^s*q+B ∧
        ∀ j ≤ 8+s, 256*q+r ≤ f^[j] (256*q+r)) :
      ∃ n ≥ M, n % 256 = r ∧ FirstDrop n (Nat.log 2 (6^h)+1) := by
    obtain ⟨q,hq,ht⟩ := realize s r B (h-s) M hs hr1 hp
    rw [show s+(h-s) = h by omega] at ht
    exact ⟨256*q+r,by omega,by omega,ht⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact family 6 206 (Or.inl rfl) (by simpa using hh) (by decide) (by decide) (residue71 f usualEven)
  · exact family 7 890 (Or.inr rfl) (by simpa using hh) (by decide) (by decide) (residue103 f usualEven)
  · exact family 6 479 (Or.inl rfl) (by simpa using hh) (by decide) (by decide) (residue167 f usualEven)
  · exact family 6 661 (Or.inl rfl) (by simpa using hh) (by decide) (by decide) (residue231 f usualEven)

/-- Exact spectrum of finite first-descent times realized by arbitrarily large
starts in each class. The proof gives no bound on the first descent of a given start. -/
theorem firstDrop_spectrum_iff (r k : ℕ) (hr : r ∈ ([71,103,167,231] : List ℕ)) :
    (∀ M, ∃ n ≥ M, n % 256 = r ∧ FirstDrop n k) ↔
    ∃ h : ℕ, (if r=103 then 7 else 6) ≤ h ∧ k = Nat.log 2 (6^h)+1 := by
  constructor
  · intro hmany
    obtain ⟨n, hn, hres, hd, hp⟩ := hmany (6^k+1)
    have hr' : r=71 ∨ r=103 ∨ r=167 ∨ r=231 := by simpa using hr
    have hmin : (if r=103 then 19 else 16) ≤ k := by
      by_contra! hk
      have h := minimum f usualEven r (n/256) k hr' hk
      rw [show 256*(n/256)+r=n by omega] at h
      exact hd.not_ge h
    have hk : 1 < k := by split_ifs at hmin <;> omega
    obtain ⟨_, _, hlow, hhigh⟩ :=
      firstDescent_oddUpdates_bounds_of_one_lt n k hk (by omega) hp hd
    let h := oddUpdates n k
    have hK : k = Nat.log 2 (6^h)+1 :=
      by simpa only [Nat.zero_add] using
           thresholdExponentUnique 0 h k (by simpa [h] using hlow) (by simpa [h] using hhigh)
    refine ⟨h, ?_, hK⟩
    change 2^(k-1) < 6^h at hlow
    by_cases he : r=103
    · simp only [if_pos he] at hmin ⊢
      by_contra! hh
      have hsmall := Nat.pow_le_pow_right (by decide : 0 < (6:ℕ)) (show h ≤ 6 by omega)
      have hbig := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 18 ≤ k-1 by omega)
      omega
    · simp only [if_neg he] at hmin ⊢
      by_contra! hh
      have hsmall := Nat.pow_le_pow_right (by decide : 0 < (6:ℕ)) (show h ≤ 5 by omega)
      have hbig := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 15 ≤ k-1 by omega)
      omega
  · rintro ⟨h, hh, rfl⟩ M
    exact realize_spectrum r h M hr hh

end StrangeSeriesSpectrum
