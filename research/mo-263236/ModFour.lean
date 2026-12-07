import OMAStatements.S_mo_263236

/-! # Modulo-four obstructions for symmetric harmonic sums

Group the factors (1+iX) into blocks of four. The square of the correction
term vanishes modulo four. This detects odd complementary degrees where
reduction modulo two does not suffice. The binomial parity lemma
`mersenne_choose` is adapted from @jh005479-sudo, commit
b0967119158c9e95145fdd0a3ad09e781140873a, reductions/mo-263236.R2.lean.
The complementary-degree viewpoint and prior mod-two work are documented
in project notes 644122 and 798899. For n = 4q with q odd and
choose(q, floor(d/2)) odd, the valuation at k = n-d is
(d mod 2) - v₂(n!). In particular every k from n/2 to n is excluded
when q = 2^a - 1, a > 0. The full finiteness problem remains open.

Target definition: statements/mo-263236.lean at lefttosolve2/open-math-agents.
Lean environment: formal-conjectures commit 9097e2f90e66.
-/

open Finset OMA.S_mo_263236
open scoped BigOperators

namespace W263

private theorem H_succ_succ (n k : ℕ) :
    H (n + 1) (k + 1) = H n (k + 1) + (1 / ((n + 1 : ℕ) : ℚ)) * H n k := by
  have hfresh : n + 1 ∉ Icc 1 n := by simp
  have hrow : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
    ext j
    simp only [mem_Icc, mem_insert]
    omega
  have hdisj : Disjoint ((Icc 1 n).powersetCard (k + 1))
      (((Icc 1 n).powersetCard k).image (insert (n + 1))) := by
    refine disjoint_left.mpr ?_
    intro T hT hT'
    obtain ⟨S, _, rfl⟩ := mem_image.mp hT'
    exact hfresh ((mem_powersetCard.mp hT).1 (mem_insert_self _ _))
  have fresh_in_subset (d : ℕ) {S : Finset ℕ} (hS : S ∈ (Icc 1 n).powersetCard d) :
      n + 1 ∉ S := fun h => hfresh ((mem_powersetCard.mp hS).1 h)
  unfold H
  rw [hrow, powersetCard_succ_insert hfresh, sum_union hdisj, sum_image]
  · rw [mul_sum]
    congr 1
    refine sum_congr rfl fun S hS => ?_
    rw [prod_insert (fresh_in_subset k hS)]
  · intro S hS T hT h
    have herase := congrArg (fun U : Finset ℕ => U.erase (n + 1)) h
    simpa [erase_insert (fresh_in_subset k hS), erase_insert (fresh_in_subset k hT)] using herase

/-- Multiplication by `n!` identifies `H n k` with an unsigned Stirling number. -/
theorem factorial_mul_H_eq_stirlingFirst (n k : ℕ) :
    (n.factorial : ℚ) * H n k = ((n + 1).stirlingFirst (k + 1) : ℚ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [H, Nat.stirlingFirst_one_right]
    | succ k =>
      have hzero : (1 : ℕ).stirlingFirst (k + 1 + 1) = 0 :=
        Nat.stirlingFirst_eq_zero_of_lt (by omega)
      have hp : (∅ : Finset ℕ).powersetCard (k + 1) = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        simp
      simp [H, hp, hzero]
  | succ n ih =>
    cases k with
    | zero => simp [H, Nat.stirlingFirst_one_right]
    | succ k =>
      rw [H_succ_succ, Nat.factorial_succ, Nat.stirlingFirst_succ_succ]
      push_cast
      rw [← ih (k + 1), ← ih k]
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      field_simp

end W263

open Polynomial
open scoped BigOperators

namespace W263

/-- The product whose coefficients encode unsigned first-kind Stirling numbers modulo four. -/
noncomputable def row (n : ℕ) : Polynomial (ZMod 4) :=
  ∏ i ∈ Finset.range n, (1 + C ((i + 1 : ℕ) : ZMod 4) * X)

private theorem row_succ_expand (n : ℕ) :
    row (n + 1) = row n + (row n * C ((n + 1 : ℕ) : ZMod 4)) * X := by
  unfold row
  rw [Finset.prod_range_succ, mul_add, mul_one, ← mul_assoc]

private theorem row_coeff_zero (n : ℕ) : (row n).coeff 0 = 1 := by
  induction n with
  | zero => simp [row]
  | succ n ih => simpa [row_succ_expand] using ih

private theorem row_coeff_succ (n d : ℕ) :
    (row (n + 1)).coeff (d + 1) =
      (row n).coeff (d + 1) + (row n).coeff d * ((n + 1 : ℕ) : ZMod 4) := by
  rw [row_succ_expand, coeff_add, coeff_mul_X, coeff_mul_C]

private theorem row_coeff_of_lt (n d : ℕ) (hd : n < d) : (row n).coeff d = 0 := by
  induction n generalizing d with
  | zero => simp [row, coeff_one, Nat.ne_of_gt hd]
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d => rw [row_coeff_succ, ih (d + 1) (by omega), ih d (by omega), zero_mul, add_zero]

/-- The coefficient of degree `d` in `row n` is the Stirling number with cycle count `n-d+1`. -/
theorem row_coeff (n d : ℕ) (hd : d ≤ n) :
    (row n).coeff d = (((n + 1).stirlingFirst (n - d + 1) : ℕ) : ZMod 4) := by
  induction n generalizing d with
  | zero =>
    have hz : d = 0 := by omega
    subst d
    simp [row, Nat.stirlingFirst_self]
  | succ n ih =>
    cases d with
    | zero => simpa [Nat.stirlingFirst_self] using row_coeff_zero (n + 1)
    | succ d =>
      have hd' : d ≤ n := by omega
      rw [row_coeff_succ, ih d hd']
      have hsub : n + 1 - (d + 1) = n - d := by omega
      have hrec := congrArg (fun m : ℕ => (m : ZMod 4))
        (Nat.stirlingFirst_succ_succ (n + 1) (n - d))
      push_cast at hrec
      rw [hsub, hrec]
      by_cases h : d + 1 ≤ n
      · rw [ih (d + 1) h]
        have hsub' : n - (d + 1) + 1 = n - d := by omega
        rw [hsub', Nat.cast_add, Nat.cast_one]
        ac_rfl
      · have hsub' : n - d = 0 := by omega
        rw [row_coeff_of_lt n (d + 1) (by omega), hsub', Nat.stirlingFirst_succ_zero]
        simp [mul_comm]

end W263

open Polynomial

namespace W263

theorem add_two_mul_pow_succ (A B : Polynomial (ZMod 4)) (m : ℕ) :
    (A + 2 * B) ^ (m + 1) = A ^ (m + 1) + 2 * ((m + 1 : ℕ) : Polynomial (ZMod 4)) * B * A ^ m := by
  have htwo : (2 : Polynomial (ZMod 4)) ^ 2 = 0 := by
    rw [show (2 : Polynomial (ZMod 4)) ^ 2 = 4 by ring]
    exact CharP.cast_eq_zero (Polynomial (ZMod 4)) 4
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      (A + 2 * B) ^ (m + 1 + 1) = (A ^ (m + 1) + 2 * ((m + 1 : ℕ) : Polynomial (ZMod 4)) * B * A ^ m) * (A + 2 * B) := by
        rw [pow_succ, ih]
      _ = A ^ (m + 1 + 1) + 2 * ((m + 1 + 1 : ℕ) : Polynomial (ZMod 4)) * B * A ^ (m + 1) +
          (2 : Polynomial (ZMod 4)) ^ 2 * ((m + 1 : ℕ) : Polynomial (ZMod 4)) * B ^ 2 * A ^ m := by
        rw [pow_succ A (m + 1), pow_succ A m]
        push_cast
        ring
      _ = _ := by simp [htwo]

theorem add_two_mul_pow (A B : Polynomial (ZMod 4)) (m : ℕ) :
    (A + 2 * B) ^ m = A ^ m + 2 * (m : Polynomial (ZMod 4)) * B * A ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ m => simpa using add_two_mul_pow_succ A B m

theorem one_add_two_mul_X_pow (m : ℕ) :
    ((1 : Polynomial (ZMod 4)) + 2 * X) ^ m = 1 + 2 * (m : Polynomial (ZMod 4)) * X := by
  simpa using add_two_mul_pow 1 X m

end W263

namespace W263

open Polynomial

noncomputable def base : Polynomial (ZMod 4) := 1 - X ^ 2

noncomputable def bump : Polynomial (ZMod 4) := X + X ^ 3

private theorem four_eq_zero : (4 : Polynomial (ZMod 4)) = 0 := by
  rw [← C_ofNat, show (4 : ZMod 4) = 0 by decide, map_zero]

private theorem two_mul_bump : (2 : Polynomial (ZMod 4)) * bump = 2 * X * base := by
  unfold bump base
  linear_combination X ^ 3 * four_eq_zero

theorem closed_eq (q : ℕ) (hq : 0 < q) :
    base ^ q + 2 * (q : Polynomial (ZMod 4)) * bump * base ^ (q - 1) =
      base ^ q + X * (C (2 * (q : ZMod 4)) * base ^ q) := by
  have hp : base ^ (q - 1) * base = base ^ q := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
  calc
    _ = base ^ q + (q : Polynomial (ZMod 4)) * (2 * bump) * base ^ (q - 1) := by ring
    _ = base ^ q + X * (C (2 * (q : ZMod 4)) * (base ^ (q - 1) * base)) := by
      rw [two_mul_bump, map_mul, C_ofNat, C_eq_natCast]
      ring
    _ = _ := by rw [hp]

private theorem coeff_base_pow_odd (q j : ℕ) : (base ^ q).coeff (2 * j + 1) = 0 := by
  have he : base ^ q = expand (ZMod 4) 2 ((1 - X) ^ q) := by simp [base]
  rw [he, coeff_expand (by decide : 0 < 2), if_neg (by omega : ¬ 2 ∣ 2 * j + 1)]

private theorem coeff_one_sub_X_pow (q j : ℕ) :
    ((1 - X : Polynomial (ZMod 4)) ^ q).coeff j =
      (-1 : ZMod 4) ^ j * (q.choose j : ZMod 4) := by
  rw [sub_eq_add_neg, add_comm, add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, one_pow, mul_one]
  have hr (i : ℕ) :
      ((-X : Polynomial (ZMod 4)) ^ i * (q.choose i : Polynomial (ZMod 4))).coeff j =
        if j = i then (-1 : ZMod 4) ^ i * (q.choose i : ZMod 4) else 0 := by
    have he : (-X : Polynomial (ZMod 4)) ^ i * (q.choose i : Polynomial (ZMod 4)) =
        C ((-1 : ZMod 4) ^ i * (q.choose i : ZMod 4)) * X ^ i := by
      rw [show (-X : Polynomial (ZMod 4)) = C (-1) * X by simp, mul_pow,
        map_mul, map_pow, C_eq_natCast]
      ring
    rw [he, coeff_C_mul_X_pow]
  simp_rw [hr]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hj
    have hqj : q < j := by
      simp only [Finset.mem_range] at hj
      omega
    simp [Nat.choose_eq_zero_of_lt hqj]

private theorem coeff_base_pow_even (q j : ℕ) :
    (base ^ q).coeff (2 * j) = (-1 : ZMod 4) ^ j * (q.choose j : ZMod 4) := by
  have he : base ^ q = expand (ZMod 4) 2 ((1 - X) ^ q) := by simp [base]
  rw [he, coeff_expand_mul' (by decide : 0 < 2), coeff_one_sub_X_pow]

private theorem two_mul_natCast_of_odd (n : ℕ) (hn : Odd n) : (2 : ZMod 4) * n = 2 := by
  obtain ⟨k, hk⟩ := hn
  rw [hk]
  push_cast
  calc
    _ = (4 : ZMod 4) * (k : ZMod 4) + 2 := by ring
    _ = 2 := by rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]

private theorem two_mul_neg_one_pow (j : ℕ) : (2 : ZMod 4) * (-1 : ZMod 4) ^ j = 2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ← mul_assoc, ih]; decide

theorem closed_coeff_odd (q j : ℕ) (hq : Odd q) (hj : Odd (q.choose j)) :
    (base ^ q + 2 * (q : Polynomial (ZMod 4)) * bump * base ^ (q - 1)).coeff
      (2 * j + 1) = 2 := by
  rw [closed_eq q (by obtain ⟨k, hk⟩ := hq; omega), coeff_add, coeff_base_pow_odd,
    zero_add, coeff_X_mul, coeff_C_mul, coeff_base_pow_even, two_mul_natCast_of_odd q hq,
    ← mul_assoc, two_mul_neg_one_pow, two_mul_natCast_of_odd _ hj]

theorem closed_coeff_even (q j : ℕ) (hq : 0 < q) :
    (base ^ q + 2 * (q : Polynomial (ZMod 4)) * bump * base ^ (q - 1)).coeff
      (2 * j) = (-1 : ZMod 4) ^ j * (q.choose j : ZMod 4) := by
  rw [closed_eq q hq, coeff_add, coeff_base_pow_even]
  cases j with
  | zero => simp
  | succ j =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, coeff_X_mul, coeff_C_mul,
      coeff_base_pow_odd, mul_zero, add_zero]

theorem closed_coeff_even_mod_two (q j : ℕ) (hq : 0 < q) :
    ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
      ((base ^ q + 2 * (q : Polynomial (ZMod 4)) * bump * base ^ (q - 1)).coeff
        (2 * j)) = (q.choose j : ZMod 2) := by
  rw [closed_coeff_even q j hq, map_mul, map_pow, map_neg, map_one, map_natCast,
    show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul]

theorem closed_coeff_even_mod_two_ne_zero (q j : ℕ) (hq : 0 < q)
    (hj : Odd (q.choose j)) :
    ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)
      ((base ^ q + 2 * (q : Polynomial (ZMod 4)) * bump * base ^ (q - 1)).coeff
        (2 * j)) ≠ 0 := by
  rw [closed_coeff_even_mod_two q j hq]
  exact ZMod.natCast_ne_zero_iff_odd.mpr hj

end W263

namespace W263

open Polynomial Finset

theorem row_four (q : ℕ) : row (4*q) = (base + 2*bump)^q := by
  have hc : (4:Polynomial (ZMod 4)) = 0 := CharP.cast_eq_zero _ 4
  have hc' : (4:ZMod 4) = 0 := by decide
  have step (n : ℕ) : row (n+1) = row n * (1 + Polynomial.C ((n+1:ℕ):ZMod 4)*X) := by
    simp [row, Finset.prod_range_succ]
  induction q with
  | zero => simp [row]
  | succ q ih =>
    rw [Nat.mul_succ, show 4*q+4=((((4*q+1)+1)+1)+1) by omega, step, step, step, step, ih, pow_succ]
    have lift (j : ℕ) : C (((4*q+j:ℕ):ZMod 4)) = (j : Polynomial (ZMod 4)) := by
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hc',zero_mul,zero_add,map_natCast]
    simp only [Nat.add_assoc,Nat.reduceAdd,lift]
    norm_num only [Nat.cast_ofNat, hc, zero_mul, add_zero, mul_one, one_mul]
    have product_block (F : Polynomial (ZMod 4)) :
        F*(1+X)*(1+2*X)*(1+3*X)*(1+4*X) = F*(base+2*bump) := by
      rw [hc]
      simp only [zero_mul,add_zero,mul_one]
      unfold base bump
      linear_combination F * (X+3*X^2+X^3) * hc
    exact product_block _

theorem factorial_half (n : ℕ) : n/2 ≤ padicValNat 2 n.factorial := by
  have h := padicValNat_factorial_mul (p:=2) (n/2)
  rw [padicValNat_mul_div_factorial] at h
  omega

end W263

namespace W263
open Nat
theorem mersenne_choose (h r : ℕ) (hr : r < 2^h) : (2^h-1).choose r % 2 = 1 := by
  induction h generalizing r with
  | zero =>
    have : r=0 := by simpa using hr
    simp [this]
  | succ h ih =>
    have pos : 0 < 2^h := by positivity
    rw [pow_succ] at hr ⊢
    have pass := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2)
      (n:=2^h*2-1) (k:=r)
    have odd : (2^h*2-1)%2=1 := by omega
    have half : (2^h*2-1)/2=2^h-1 := by omega
    have digit : (1:ℕ).choose (r%2) = 1 := by
      rcases (show r%2=0 ∨ r%2=1 by omega) with e | e <;> simp [e]
    rw [odd,half,digit,one_mul] at pass
    unfold Nat.ModEq at pass
    rw [pass]
    exact ih (r/2) (by omega)


end W263

namespace W263

open Polynomial

theorem numerator_mod_four (q d : ℕ) (hd : d ≤ 4*q) :
    (((4*q+1).stirlingFirst (4*q-d+1) : ℕ) : ZMod 4) =
    (base^q+2*(q:Polynomial (ZMod 4))*bump*base^(q-1)).coeff d := by
  rw [← row_coeff (4*q) d hd, row_four, add_two_mul_pow]

theorem half_row_value (q d : ℕ) (hq : Odd q) (hd : d ≤ 4*q)
    (hj : Odd (q.choose (d/2))) :
    padicValRat 2 (OMA.S_mo_263236.H (4*q) (4*q-d)) =
      ((d%2 : ℕ) : ℤ) - (padicValNat 2 (4*q).factorial : ℤ) := by
  let n := (4*q+1).stirlingFirst (4*q-d+1)
  have hmod := numerator_mod_four q d hd
  change (n : ZMod 4) = _ at hmod
  have hnval : n ≠ 0 ∧ padicValNat 2 n = d%2 := by
    by_cases he : d%2 = 0
    · have hqpos : 0 < q := by obtain ⟨k, hk⟩ := hq; omega
      have hcoeff := closed_coeff_even_mod_two_ne_zero q (d/2) hqpos hj
      rw [← show d = 2*(d/2) by omega, ← hmod, map_natCast] at hcoeff
      have hn : n ≠ 0 := by
        intro hz
        simp [hz] at hcoeff
      have hndvd : ¬ 2 ∣ n :=
        fun h => hcoeff ((ZMod.natCast_eq_zero_iff n 2).mpr h)
      have hval : ¬ 1 ≤ padicValNat 2 n := by
        intro h
        apply hndvd
        simpa using (padicValNat_dvd_iff_le (p := 2) (n := 1) hn).mpr h
      exact ⟨hn, by omega⟩
    · have hcoeff := closed_coeff_odd q (d/2) hq hj
      rw [← show d = 2*(d/2)+1 by omega, ← hmod] at hcoeff
      have hrem : n%4 = 2 := (ZMod.natCast_eq_natCast_iff' n 2 4).mp hcoeff
      have hn : n ≠ 0 := by omega
      have hlo : 1 ≤ padicValNat 2 n := one_le_padicValNat_of_dvd hn (by omega)
      have hhi : padicValNat 2 n < 2 := by
        by_contra! h
        have hdiv : 4 ∣ n := (padicValNat_dvd_iff_le (p := 2) (n := 2) hn).mpr h
        omega
      exact ⟨hn, by omega⟩
  have hH : OMA.S_mo_263236.H (4*q) (4*q-d) = (n : ℚ) / (4*q).factorial := by
    apply (eq_div_iff (by positivity)).mpr
    simpa only [n, mul_comm] using factorial_mul_H_eq_stirlingFirst (4*q) (4*q-d)
  rw [hH, padicValRat.div (by exact_mod_cast hnval.1) (by positivity),
    ← padicValRat_of_nat, ← padicValRat_of_nat, hnval.2]

theorem half_row_neg (q d : ℕ) (hq : Odd q) (hd : d ≤ 4*q)
    (hj : Odd (q.choose (d/2))) :
    padicValRat 2 (OMA.S_mo_263236.H (4*q) (4*q-d)) < 0 := by
  rw [half_row_value q d hq hd hj]
  have h := factorial_half (4*q)
  obtain ⟨t, ht⟩ := hq
  omega

/-- For n=4(2^a-1) the full upper half of the row has negative 2-adic order. -/
theorem mersenne_rows (a k : ℕ) (ha : 0<a)
    (lo : 2*(2^a-1) ≤ k) (hi : k ≤ 4*(2^a-1)) :
    padicValRat 2 (OMA.S_mo_263236.H (4*(2^a-1)) k) < 0 := by
  let q := 2^a-1
  have hpos : 0 < 2^a := by positivity
  have ho : Odd q := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    change Odd (2^(b+1)-1)
    rw [pow_succ]
    have hp : 0 < 2^b := by positivity
    exact ⟨2^b-1, by omega⟩
  change 2*q ≤ k at lo
  change k ≤ 4*q at hi
  have hj : Odd (q.choose ((4*q-k)/2)) := by
    apply Nat.odd_iff.mpr
    apply mersenne_choose
    dsimp [q] at *
    omega
  have h := half_row_neg q (4*q-k) ho (by omega) hj
  rwa [Nat.sub_sub_self hi] at h

end W263
