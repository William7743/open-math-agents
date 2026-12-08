import OMAStatements.S_oeis_a121255
import Mathlib

/-!
# OEIS A121254 for the periodic strip used by the companion A121255 statement

Six-carbon circuits are counted by the same labelled matching-pair walks at
total cost six. We use index zero for the empty strip; all positive terms
retain the OEIS offset. The closed form was published by Lukovits and Janežič
(2004), DOI 10.1021/ci034240k; see also Miličević and Trinajstić (2006),
section 2.5.3, equation (65), and their Fibonacci normalization in Table 5.

The proof below uses the transfer rules directly. Each sparse row records
counts of residual states after one more transfer. An integer relation
among these rows proves the recurrence at arbitrary indices. The final
binomial sum is the defining transform of A117202.

Sources: https://oeis.org/A121254 and https://oeis.org/A117202 .
-/

namespace Nanotube

open OMA.S_oeis_a121255

def counts (n : ℕ) (s t : Pair) (d : ℕ) : ℤ :=
  ((walks n s).count (t, d) : ℤ)

theorem counts_zero (s t : Pair) (d : ℕ) :
    counts 0 s t d = if s = t ∧ d = 0 then 1 else 0 := by
  have hz : (0 = d) ↔ (d = 0) := eq_comm
  simp [counts, walks, List.count_eq_countP, hz]

private theorem count_shift (l : List (Pair × ℕ)) (t : Pair) (c d : ℕ) :
    (l.map fun v => (v.1, c + v.2)).count (t, d) =
      if c ≤ d then l.count (t, d - c) else 0 := by
  rw [List.count_eq_countP, List.countP_map]
  by_cases h : c ≤ d
  · rw [if_pos h, List.count_eq_countP]
    apply List.countP_congr
    rintro ⟨u, e⟩ _
    simp only [Function.comp_apply, beq_iff_eq, Prod.mk.injEq]
    have he : c + e = d ↔ e = d - c := by omega
    rw [he]
  · rw [if_neg h, List.countP_eq_zero]
    rintro ⟨u, e⟩ _ hu
    simp only [Function.comp_apply, beq_iff_eq, Prod.mk.injEq] at hu
    omega

theorem counts_succ (n : ℕ) (s t : Pair) (d : ℕ) :
    counts (n + 1) s t d =
      ((unitSteps s).map fun u => if u.2 ≤ d then counts n u.1 t (d - u.2) else 0).sum := by
  simp only [counts, walks, List.count_flatMap, Nat.cast_list_sum, List.map_map,
    Function.comp_def, count_shift, Nat.cast_ite, Nat.cast_zero]

theorem circuits_eq_sum (n d : ℕ) :
    circuits n d = ∑ s : Pair, counts n s s d := rfl

end Nanotube

namespace NanoSparse

abbrev Row (K : Type*) := List (K × ℤ)

variable {K : Type*}

def eval (r : Row K) (f : K → ℤ) : ℤ :=
  (r.map fun p => p.2 * f p.1).sum

def tally [DecidableEq K] (r : Row K) (k : K) : ℤ :=
  (r.map fun p => if k = p.1 then p.2 else 0).sum

def agree [DecidableEq K] (r q : Row K) : Bool :=
  (r ++ q).all fun p => decide (tally r p.1 = tally q p.1)

private theorem eval_sum_tally [DecidableEq K] (r : Row K) (f : K → ℤ)
    (s : Finset K) (hs : ∀ p ∈ r, p.1 ∈ s) :
    eval r f = ∑ k ∈ s, tally r k * f k := by
  induction r with
  | nil => simp [eval, tally]
  | cons p r ih =>
    have hp : p.1 ∈ s := hs p (List.mem_cons_self ..)
    have hr : ∀ a ∈ r, a.1 ∈ s := fun a ha => hs a (List.mem_cons_of_mem p ha)
    have hOne : (∑ k ∈ s, (if k = p.1 then p.2 else 0) * f k) = p.2 * f p.1 := by
      rw [Finset.sum_eq_single p.1]
      · simp
      · intro k hk hne
        simp [hne]
      · exact fun h => (h hp).elim
    calc
      eval (p :: r) f = p.2 * f p.1 + eval r f := by simp [eval]
      _ = (∑ k ∈ s, (if k = p.1 then p.2 else 0) * f k) +
          (∑ k ∈ s, tally r k * f k) := by rw [hOne, ih hr]
      _ = ∑ k ∈ s, tally (p :: r) k * f k := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        simp [tally, add_mul]

theorem eval_congr [DecidableEq K] (r q : Row K) (f : K → ℤ)
    (h : agree r q = true) : eval r f = eval q f := by
  let s := ((r ++ q).map Prod.fst).toFinset
  have hr : ∀ p ∈ r, p.1 ∈ s := fun p hp =>
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_append_left q hp))
  have hq : ∀ p ∈ q, p.1 ∈ s := fun p hp =>
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_append_right r hp))
  rw [eval_sum_tally r f s hr, eval_sum_tally q f s hq]
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  rw [of_decide_eq_true (List.all_eq_true.mp h p hp)]

def scale (n : ℤ) (r : Row K) : Row K :=
  r.map fun p => (p.1, n * p.2)

theorem eval_scale (n : ℤ) (r : Row K) (f : K → ℤ) :
    eval (scale n r) f = n * eval r f := by
  induction r with
  | nil => simp [eval, scale]
  | cons p r ih =>
    simpa [eval, scale, mul_assoc, mul_add] using
      congrArg (fun x => n * (p.2 * f p.1) + x) ih

theorem eval_append (r q : Row K) (f : K → ℤ) :
    eval (r ++ q) f = eval r f + eval q f := by
  simp [eval]

def expand (step : K → List K) (r : Row K) : Row K :=
  r.flatMap fun p => (step p.1).map fun j => (j, p.2)

private theorem eval_map_const (f : K → ℤ) (c : ℤ) (ks : List K) :
    eval (ks.map fun k => (k, c)) f = c * (ks.map f).sum := by
  induction ks with
  | nil => simp [eval]
  | cons k ks ih =>
    simpa [eval, mul_add] using congrArg (fun x => c * f k + x) ih

theorem eval_expand (step : K → List K) (r : Row K) (f : K → ℤ) :
    eval (expand step r) f = eval r (fun k => ((step k).map f).sum) := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    change eval ((step p.1).map (fun j => (j, p.2)) ++ expand step r) f = _
    rw [eval_append, eval_map_const, ih]
    rfl

end NanoSparse

/- Eight kernel-checked steps of the transfer operator at cost six. -/
namespace NanoTrace
open NanoSparse OMA.S_oeis_a121255
abbrev Key := Pair × Pair × ℕ
def next (k : Key) : List Key := (unitSteps k.1).filterMap fun u =>
  if u.2 ≤ k.2.2 then some (u.1,k.2.1,k.2.2-u.2) else none

def row : ℕ → Row Key
  | 0 => [((0,0,6),1), ((1,1,6),1), ((2,2,6),1), ((3,3,6),1),
      ((4,4,6),1), ((5,5,6),1), ((6,6,6),1), ((7,7,6),1),
      ((8,8,6),1), ((9,9,6),1), ((10,10,6),1), ((11,11,6),1),
      ((12,12,6),1), ((13,13,6),1), ((14,14,6),1), ((15,15,6),1)]
  | 1 => [((0,0,0),2), ((0,0,6),2), ((0,3,1),1), ((0,3,5),1),
      ((0,12,1),1), ((0,12,5),1), ((0,15,6),1), ((1,1,2),1),
      ((2,2,2),2), ((2,14,3),1), ((3,0,1),1), ((3,3,0),1),
      ((3,12,0),1), ((3,15,1),1), ((4,4,2),1), ((5,5,6),1),
      ((7,4,1),1), ((7,7,2),1), ((8,8,2),2), ((8,11,3),1),
      ((10,10,6),1), ((11,8,1),1), ((11,11,2),1), ((12,0,1),1),
      ((12,3,0),1), ((12,12,0),1), ((12,15,1),1), ((13,1,1),1),
      ((13,13,2),1), ((14,2,1),1), ((14,14,2),1), ((15,0,6),1),
      ((15,3,5),1), ((15,12,5),1), ((15,15,6),1)]
  | 2 => [((0,0,0),10), ((0,0,6),5), ((0,3,1),2), ((0,3,5),3),
      ((0,12,1),2), ((0,12,5),3), ((0,15,0),4), ((0,15,6),3),
      ((3,0,1),3), ((3,3,0),2), ((3,12,0),2), ((3,15,1),2),
      ((5,5,6),1), ((10,10,6),1), ((12,0,1),3), ((12,3,0),2),
      ((12,12,0),2), ((12,15,1),2), ((15,0,0),4), ((15,0,6),3),
      ((15,3,1),1), ((15,3,5),2), ((15,12,1),1), ((15,12,5),2),
      ((15,15,0),2), ((15,15,6),2)]
  | 3 => [((0,0,0),40), ((0,0,6),13), ((0,3,1),5), ((0,3,5),8),
      ((0,12,1),5), ((0,12,5),8), ((0,15,0),20), ((0,15,6),8),
      ((3,0,1),8), ((3,3,0),5), ((3,12,0),5), ((3,15,1),5),
      ((5,5,6),1), ((10,10,6),1), ((12,0,1),8), ((12,3,0),5),
      ((12,12,0),5), ((12,15,1),5), ((15,0,0),20), ((15,0,6),8),
      ((15,3,1),3), ((15,3,5),5), ((15,12,1),3), ((15,12,5),5),
      ((15,15,0),10), ((15,15,6),5)]
  | 4 => [((0,0,0),142), ((0,0,6),34), ((0,3,1),13), ((0,3,5),21),
      ((0,12,1),13), ((0,12,5),21), ((0,15,0),76), ((0,15,6),21),
      ((3,0,1),21), ((3,3,0),13), ((3,12,0),13), ((3,15,1),13),
      ((5,5,6),1), ((10,10,6),1), ((12,0,1),21), ((12,3,0),13),
      ((12,12,0),13), ((12,15,1),13), ((15,0,0),76), ((15,0,6),21),
      ((15,3,1),8), ((15,3,5),13), ((15,12,1),8), ((15,12,5),13),
      ((15,15,0),40), ((15,15,6),13)]
  | 5 => [((0,0,0),470), ((0,0,6),89), ((0,3,1),34), ((0,3,5),55),
      ((0,12,1),34), ((0,12,5),55), ((0,15,0),260), ((0,15,6),55),
      ((3,0,1),55), ((3,3,0),34), ((3,12,0),34), ((3,15,1),34),
      ((5,5,6),1), ((10,10,6),1), ((12,0,1),55), ((12,3,0),34),
      ((12,12,0),34), ((12,15,1),34), ((15,0,0),260), ((15,0,6),55),
      ((15,3,1),21), ((15,3,5),34), ((15,12,1),21), ((15,12,5),34),
      ((15,15,0),142), ((15,15,6),34)]
  | 6 => [((0,0,0),1488), ((0,0,6),233), ((0,3,1),89), ((0,3,5),144),
      ((0,12,1),89), ((0,12,5),144), ((0,15,0),840), ((0,15,6),144),
      ((3,0,1),144), ((3,3,0),89), ((3,12,0),89), ((3,15,1),89),
      ((5,5,6),1), ((10,10,6),1), ((12,0,1),144), ((12,3,0),89),
      ((12,12,0),89), ((12,15,1),89), ((15,0,0),840), ((15,0,6),144),
      ((15,3,1),55), ((15,3,5),89), ((15,12,1),55), ((15,12,5),89),
      ((15,15,0),470), ((15,15,6),89)]
  | 7 => [((0,0,0),4570), ((0,0,6),610), ((0,3,1),233), ((0,3,5),377),
      ((0,12,1),233), ((0,12,5),377), ((0,15,0),2616), ((0,15,6),377),
      ((3,0,1),377), ((3,3,0),233), ((3,12,0),233), ((3,15,1),233),
      ((5,5,6),1), ((10,10,6),1), ((12,0,1),377), ((12,3,0),233),
      ((12,12,0),233), ((12,15,1),233), ((15,0,0),2616), ((15,0,6),377),
      ((15,3,1),144), ((15,3,5),233), ((15,12,1),144), ((15,12,5),233),
      ((15,15,0),1488), ((15,15,6),233)]
  | 8 => [((0,0,0),13730), ((0,0,6),1597), ((0,3,1),610), ((0,3,5),987),
      ((0,12,1),610), ((0,12,5),987), ((0,15,0),7940), ((0,15,6),987),
      ((3,0,1),987), ((3,3,0),610), ((3,12,0),610), ((3,15,1),610),
      ((5,5,6),1), ((10,10,6),1), ((12,0,1),987), ((12,3,0),610),
      ((12,12,0),610), ((12,15,1),610), ((15,0,0),7940), ((15,0,6),987),
      ((15,3,1),377), ((15,3,5),610), ((15,12,1),377), ((15,12,5),610),
      ((15,15,0),4570), ((15,15,6),610)]
  | _ => []

def base (k : Key) : ℤ := if k.1 = k.2.1 ∧ k.2.2 = 0 then 1 else 0

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem step0 : agree (expand next (row 0)) (row 1) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem step1 : agree (expand next (row 1)) (row 2) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem step2 : agree (expand next (row 2)) (row 3) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem step3 : agree (expand next (row 3)) (row 4) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem step4 : agree (expand next (row 4)) (row 5) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem step5 : agree (expand next (row 5)) (row 6) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem step6 : agree (expand next (row 6)) (row 7) = true := by decide
set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem step7 : agree (expand next (row 7)) (row 8) = true := by decide

theorem transition {i : ℕ} (h : i < 8) : agree (expand next (row i)) (row (i+1)) = true := by
  interval_cases i
  · exact step0
  · exact step1
  · exact step2
  · exact step3
  · exact step4
  · exact step5
  · exact step6
  · exact step7

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem certificate : agree (row 8 ++ scale 17 (row 6) ++ scale 7 (row 4))
    (scale 7 (row 7) ++ scale 17 (row 5) ++ row 3) = true := by decide

theorem initials : ∀ (i : Fin 8), eval (row i.val) base = (![0,4,16,60,208,680,2136,6524] : Fin 8 → ℤ) i := by
  decide

end NanoTrace

namespace Nanotube
open OMA.S_oeis_a121255
theorem eq_of_difference_zero {f g : ℕ → ℤ}
    (hf : ∀ n, difference f n = 0) (hg : ∀ n, difference g n = 0)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) :
    f = g := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | _ | n
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · change f (n + 4) = g (n + 4)
      have hf' := hf n
      have hg' := hg n
      unfold difference at hf' hg'
      rw [ih (n + 3) (by omega), ih (n + 2) (by omega), ih (n + 1) (by omega),
        ih n (by omega)] at hf'
      linarith only [hf', hg']

end Nanotube

namespace NanoSix

open OMA.S_oeis_a121255

private theorem stride_one_recurrence (n : ℕ) :
    stride 1 (n + 2) = 3 * stride 1 (n + 1) - stride 1 n := by
  have h₂ : (Nat.fib (2*n+3) : ℤ) = Nat.fib (2*n+1) + (Nat.fib (2*n+2) : ℤ) := by
    exact_mod_cast @Nat.fib_add_two (2*n+1)
  have h₃ : (Nat.fib (2*n+4) : ℤ) = Nat.fib (2*n+2) + (Nat.fib (2*n+3) : ℤ) := by
    exact_mod_cast @Nat.fib_add_two (2*n+2)
  have h₄ : (Nat.fib (2*n+5) : ℤ) = Nat.fib (2*n+3) + (Nat.fib (2*n+4) : ℤ) := by
    exact_mod_cast @Nat.fib_add_two (2*n+3)
  simp only [stride]
  rw [show 2*(n+2)+1 = 2*n+5 by omega, show 2*(n+1)+1 = 2*n+3 by omega]
  linarith only [h₂, h₃, h₄]

theorem formula_one_difference (n : ℕ) : difference (formula 1) n = 0 := by
  cases n with
  | zero => decide
  | succ n =>
    change
      4 * ((↑(n + 4) : ℤ) + 1) * stride 1 (n + 4) -
        6 * (4 * ((↑(n + 3) : ℤ) + 1) * stride 1 (n + 3)) +
        11 * (4 * ((↑(n + 2) : ℤ) + 1) * stride 1 (n + 2)) -
        6 * (4 * ((↑(n + 1) : ℤ) + 1) * stride 1 (n + 1)) +
        4 * ((↑n : ℤ) + 1) * stride 1 n = 0
    rw [show stride 1 (n + 4) = _ from stride_one_recurrence (n + 2),
      show stride 1 (n + 3) = _ from stride_one_recurrence (n + 1), stride_one_recurrence n]
    push_cast
    ring

theorem formula_one_initial :
    formula 1 0 = 0 ∧ formula 1 1 = 4 ∧ formula 1 2 = 16 ∧ formula 1 3 = 60 := by
  decide

open OMA.S_oeis_a121255 PowerSeries

theorem series_mk_mul_of_difference_zero (f : ℕ → ℤ)
    (h : ∀ n, difference f n = 0)
    (h0 : f 0 = 0) (h1 : f 1 = 4) (h2 : f 2 = 16) (h3 : f 3 = 60) :
    PowerSeries.mk f * (1 - 3 * X + X ^ 2) ^ 2 = 4 * X * (1 - 2 * X + 2 * X ^ 2) := by
  let F : S := PowerSeries.mk f
  change F * (1 - 3 * X + X ^ 2) ^ 2 = 4 * X * (1 - 2 * X + 2 * X ^ 2)
  have expand :
      F * (1 - 3 * X + X ^ 2) ^ 2 =
        F - C 6 * (F * X ^ 1) + C 11 * (F * X ^ 2) - C 6 * (F * X ^ 3) + F * X ^ 4 := by
    simp only [map_ofNat]
    ring
  have numerator : (4 * X * (1 - 2 * X + 2 * X ^ 2) : S) = monomial 1 4 - monomial 2 8 + monomial 3 8 := by
    have term (a : ℤ) (k : ℕ) : monomial k a = C a * X ^ k := by
      apply PowerSeries.ext
      intro d
      rw [coeff_monomial, coeff_C_mul_X_pow]
    rw [term, term, term]
    simp only [map_ofNat]
    ring
  rw [expand, numerator]
  apply PowerSeries.ext
  intro n
  simp only [F, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_monomial]
  rcases n with _ | _ | _ | _ | n
  · norm_num [h0]
  · norm_num [h0, h1]
  · norm_num [h0, h1, h2]
  · norm_num [h0, h1, h2, h3]
  · have hn := h n
    unfold difference at hn
    change f (n + 4) - 6 * (if 1 ≤ n + 4 then f (n + 4 - 1) else 0) +
      11 * (if 2 ≤ n + 4 then f (n + 4 - 2) else 0) -
      6 * (if 3 ≤ n + 4 then f (n + 4 - 3) else 0) +
      (if 4 ≤ n + 4 then f (n + 4 - 4) else 0) =
      (if n + 4 = 1 then 4 else 0) - (if n + 4 = 2 then 8 else 0) + (if n + 4 = 3 then 8 else 0)
    rw [if_neg (by omega : n + 4 ≠ 1), if_pos (by omega : 1 ≤ n + 4), if_pos (by omega : 2 ≤ n + 4),
      if_pos (by omega : 3 ≤ n + 4), if_pos (by omega : 4 ≤ n + 4),
      if_neg (by omega : n + 4 ≠ 2), if_neg (by omega : n + 4 ≠ 3)]
    rw [show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
      show n + 4 - 3 = n + 1 by omega]
    simpa only [Nat.add_sub_cancel, mul_zero, sub_zero, add_zero] using hn


end NanoSix

namespace Nanotube

open Finset OMA.S_oeis_a121255

private theorem sum_choose_fib (n r : ℕ) :
    (∑ k ∈ range (n + 1), n.choose k * Nat.fib (k + r)) = Nat.fib (2 * n + r) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have step :
        (∑ k ∈ range (n + 2), (n + 1).choose k * Nat.fib (k + r)) =
          (∑ k ∈ range (n + 1), n.choose k * Nat.fib (k + r)) +
          (∑ k ∈ range (n + 1), n.choose k * Nat.fib (k + (r + 1))) := by
      simpa only [Nat.cast_id, Nat.add_right_comm _ 1 r, Nat.add_assoc] using
        Finset.sum_choose_succ_mul (R := ℕ) (fun k _ => Nat.fib (k + r)) n
    rw [step, ih r, ih (r + 1)]
    rw [show 2 * (n + 1) + r = (2 * n + r) + 2 by omega, Nat.fib_add_two, Nat.add_assoc]

theorem weightedFib_succ (n : ℕ) :
    weightedFib (n + 1) = (n + 1) * Nat.fib (2 * n + 1) := by
  unfold weightedFib
  rw [Finset.sum_range_succ']
  simp only [Nat.mul_zero, Nat.zero_mul, add_zero]
  simp_rw [← Nat.add_one_mul_choose_eq, Nat.mul_assoc]
  rw [← Finset.mul_sum, sum_choose_fib n 1]

end Nanotube

namespace NanoTrace

open NanoSparse Nanotube NanoSix OMA.S_oeis_a121255

def value (n : ℕ) (k : Key) : ℤ := counts n k.1 k.2.1 k.2.2

theorem value_zero : value 0 = base := by
  funext k
  exact counts_zero _ _ _

theorem value_succ (n : ℕ) (k : Key) : value (n+1) k = ((next k).map (value n)).sum := by
  unfold value next
  rw [counts_succ]
  generalize unitSteps k.1 = steps
  induction steps with
  | nil => rfl
  | cons u l ih =>
    by_cases h : u.2 ≤ k.2.2 <;> simp [h, ih]

/-- The initial row takes the trace at total length ten. -/
theorem trace_zero (n : ℕ) : eval (row 0) (value n) = circuits n 6 := by
  rw [circuits_eq_sum]
  simp [row, eval, value, Fin.sum_univ_succ]

theorem advance (n : ℕ) {j : ℕ} (hj : j < 8) :
    eval (row (j+1)) (value n) = eval (row j) (value (n+1)) := by
  rw [← eval_congr _ _ _ (transition hj), eval_expand]
  exact congrArg (eval (row j)) (funext (fun k => (value_succ n k).symm))

theorem trace_shift (j n : ℕ) (hj : j ≤ 8) :
    eval (row j) (value n) = circuits (n+j) 6 := by
  induction j generalizing n with
  | zero => exact trace_zero n
  | succ j ih =>
    rw [advance n (by omega), ih (n+1) (by omega), Nat.succ_add]
    rfl

private theorem trace_relation (n : ℕ) :
    circuits (n+8) 6 + 17*circuits (n+6) 6 + 7*circuits (n+4) 6 =
      7*circuits (n+7) 6 + 17*circuits (n+5) 6 + circuits (n+3) 6 := by
  have h := eval_congr _ _ (value n) certificate
  simp only [eval_append, eval_scale] at h
  rw [trace_shift 8 n (by decide), trace_shift 6 n (by decide), trace_shift 4 n (by decide), trace_shift 7 n (by decide), trace_shift 5 n (by decide), trace_shift 3 n (by decide)] at h
  exact h

theorem trace_initial (i : Fin 8) :
    circuits i.val 6 = (![0,4,16,60,208,680,2136,6524] : Fin 8 → ℤ) i := by
  have h := trace_shift i.val 0 (by omega)
  rw [Nat.zero_add, value_zero] at h
  exact h.symm.trans (initials i)

theorem recurrence (n : ℕ) : difference (fun m => circuits m 6) n = 0 := by
  have still (k : ℕ) : difference (fun m => circuits m 6) (k+4) =
      difference (fun m => circuits m 6) (k+3) := by
    unfold difference
    linarith only [trace_relation k]
  have init : ∀ i : Fin 4, difference (fun m => circuits m 6) i = 0 := by
    have h0 : circuits 0 6 = 0 := trace_initial 0
    have h1 : circuits 1 6 = 4 := trace_initial 1
    have h2 : circuits 2 6 = 16 := trace_initial 2
    have h3 : circuits 3 6 = 60 := trace_initial 3
    have h4 : circuits 4 6 = 208 := trace_initial 4
    have h5 : circuits 5 6 = 680 := trace_initial 5
    have h6 : circuits 6 6 = 2136 := trace_initial 6
    have h7 : circuits 7 6 = 6524 := trace_initial 7
    intro i
    fin_cases i <;> norm_num [difference, h0, h1, h2, h3, h4, h5, h6, h7]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|_|_|k
    · exact init 0
    · exact init 1
    · exact init 2
    · exact init 3
    · exact (still k).trans (ih (k+3) (by omega))

theorem closed_form : (fun n => circuits n 6) = formula 1 := by
  obtain ⟨a,b,c,d⟩ := formula_one_initial
  apply eq_of_difference_zero recurrence formula_one_difference
  · exact (trace_initial 0).trans a.symm
  · exact (trace_initial 1).trans b.symm
  · exact (trace_initial 2).trans c.symm
  · exact (trace_initial 3).trans d.symm

end NanoTrace

namespace SixCarbon
open OMA.S_oeis_a121255 Nanotube PowerSeries

/-- The three claims in the A121254 entry with the zero extension at the origin. -/
theorem enumeration :
    (∀ n, difference (fun m => circuits m 6) n = 0) ∧
    series 6 * (1 - 3 * X + X^2)^2 = 4 * X * (1 - 2 * X + 2 * X^2) ∧
    (∀ n, circuits n 6 = 4 * (weightedFib n : ℤ)) := by
  refine ⟨NanoTrace.recurrence, ?_, ?_⟩
  · exact NanoSix.series_mk_mul_of_difference_zero (fun n => circuits n 6)
      NanoTrace.recurrence (NanoTrace.trace_initial 0) (NanoTrace.trace_initial 1)
      (NanoTrace.trace_initial 2) (NanoTrace.trace_initial 3)
  · intro n
    have h := congrFun NanoTrace.closed_form n
    cases n with
    | zero => simpa [formula, weightedFib] using h
    | succ n =>
      rw [weightedFib_succ]
      simp only [formula, stride] at h
      push_cast
      simpa only [Nat.cast_succ, Nat.cast_ofNat, mul_assoc] using h

#print axioms enumeration
end SixCarbon
