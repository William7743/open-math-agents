import FormalConjectures.Wikipedia.CollatzConjecture
import Mathlib

/-! # Prescribed finite first descent in nineteen Collatz residue classes

For each residual class of Erdos1135.erdos_1135.R1.H2 and each horizon,
a full arithmetic progression has a common finite first strict drop beyond the horizon.
Iterations count the ordinary Collatz step, with an odd step followed separately by halving.
The parent statement is at
https://github.com/lefttosolve2/open-math-agents/blob/90f2521cd1cc30115d1def45d83e23ff86bedd50/reductions/Erdos1135.erdos_1135.R1.lean#L19-L24
-/


/- Finite certificates for initial affine Collatz trajectories. -/

open CollatzConjecture Function

namespace ResidueRun

private def next (c : ℕ × ℕ) : ℕ × ℕ :=
  if c.2 % 2 = 0 then (c.1 / 2, c.2 / 2) else (3 * c.1, 3 * c.2 + 1)

private def coeff (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (256, r)
  | k+1 => next (coeff r k)

private def stop (r : ℕ) : ℕ :=
  ((List.range 17).find? fun k => (coeff r k).1 % 2 == 1).getD 0

private theorem next_eval (a b q : ℕ) (ha : a % 2 = 0) :
    collatzStep (a * q + b) = (next (a,b)).1 * q + (next (a,b)).2 := by
  have hprod : a * q % 2 = 0 := by simp [Nat.mul_mod, ha]
  have hmod : (a * q + b) % 2 = b % 2 := by simp [Nat.add_mod, hprod]
  by_cases hb : b % 2 = 0
  · rw [collatzStep, if_pos (Nat.even_iff.mpr (hmod.trans hb))]
    simp only [next, hb, ↓reduceIte]
    have hx : a = 2 * (a / 2) := by omega
    have hy : b = 2 * (b / 2) := by omega
    have he : a * q + b = 2 * (a / 2 * q + b / 2) := by
      calc
        a * q + b = (2 * (a / 2)) * q + 2 * (b / 2) :=
          congrArg₂ (· + ·) (congrArg (· * q) hx) hy
        _ = _ := by ring
    omega
  · have hodd : ¬ (a * q + b) % 2 = 0 := by rwa [hmod]
    rw [collatzStep, if_neg (fun h => hodd (Nat.even_iff.mp h))]
    simp only [next, hb, ↓reduceIte]
    ring

private theorem coeff_eval (r q k : ℕ)
    (h : ∀ i < k, (coeff r i).1 % 2 = 0) :
    collatzStep^[k] (256*q+r) = (coeff r k).1*q+(coeff r k).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih (fun i hi => h i (by omega))]
    exact next_eval _ _ _ (h k (by omega))

private def residues : List ℕ :=
  [27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255]

private theorem certificate :
    ∀ j : Fin residues.length,
      let r := residues[j.val]
      let p := stop r
      (coeff r p).1 % 2 = 1 ∧
      (∀ i : Fin p, (coeff r i.val).1 % 2 = 0) ∧
      (∀ i : Fin (p+1), 256 ≤ (coeff r i.val).1 ∧ r ≤ (coeff r i.val).2) := by
  decide

theorem «prefix» {r : ℕ}
    (hr : r ∈ ([27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255] : List ℕ)) :
    ∃ p a b : ℕ, Odd a ∧ 256 ≤ a ∧ r ≤ b ∧
      ∀ q : ℕ, collatzStep^[p] (256*q+r) = a*q+b ∧
        (∀ i ≤ p, 256*q+r ≤ collatzStep^[i] (256*q+r)) := by
  change r ∈ residues at hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  let r := residues[j]
  let p := stop r
  obtain ⟨hodd, heven, hbounds⟩ := certificate ⟨j, hj⟩
  have hpar (i : ℕ) (hi : i < p) : (coeff r i).1 % 2 = 0 := heven ⟨i, hi⟩
  have hbound (i : ℕ) (hi : i ≤ p) : 256 ≤ (coeff r i).1 ∧ r ≤ (coeff r i).2 :=
    hbounds ⟨i, Nat.lt_succ_of_le hi⟩
  refine ⟨p, (coeff r p).1, (coeff r p).2, Nat.odd_iff.mpr hodd, (hbound p le_rfl).1,
    (hbound p le_rfl).2, fun q => ⟨coeff_eval r q p hpar, ?_⟩⟩
  intro i hi
  rw [coeff_eval r q i (fun j hj => hpar j (Nat.lt_of_lt_of_le hj hi))]
  exact Nat.add_le_add (Nat.mul_le_mul_right q (hbound i hi).1) (hbound i hi).2

end ResidueRun



/- Orbit formulas for consecutive odd-even pairs and consecutive halvings. -/

open Function CollatzConjecture

namespace ResidueRun

private theorem even_step (v : ℕ) : collatzStep (2 * v) = v := by
  have h : Even (2 * v) := ⟨v, by omega⟩
  rw [collatzStep, if_pos h]
  omega

private theorem odd_step (v : ℕ) (hv : 0 < v) :
    collatzStep (2 * v - 1) = 2 * (3 * v - 1) := by
  have h : ¬ Even (2 * v - 1) := by
    rintro ⟨k, hk⟩
    omega
  rw [collatzStep, if_neg h]
  omega

theorem odd_run (L y : ℕ) (hy : 0 < y) :
    collatzStep^[2 * L] (2 ^ L * y - 1) = 3 ^ L * y - 1 ∧
    ∀ i ≤ 2 * L, 2 ^ L * y - 1 ≤ collatzStep^[i] (2 ^ L * y - 1) := by
  induction L generalizing y with
  | zero =>
    simp
    omega
  | succ L ih =>
    let v := 2 ^ L * y
    have hv : 0 < v := Nat.mul_pos (by positivity) hy
    have hin : 2 ^ (L + 1) * y - 1 = 2 * v - 1 := by
      dsimp [v]
      rw [pow_succ]
      ring_nf
    have hmid : 3 * v - 1 = 2 ^ L * (3 * y) - 1 := by
      dsimp [v]
      ring_nf
    have hstep (j : ℕ) :
        collatzStep^[j + 2] (2 ^ (L + 1) * y - 1) =
          collatzStep^[j] (2 ^ L * (3 * y) - 1) := by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hin,
        odd_step v hv, even_step, hmid]
    obtain ⟨hfinish, hmin⟩ := ih (3 * y) (by omega)
    constructor
    · rw [show 2 * (L + 1) = 2 * L + 2 by omega, hstep, hfinish, pow_succ]
      ring_nf
    · intro i hi
      cases i with
      | zero => simp
      | succ i =>
        cases i with
        | zero =>
          rw [Function.iterate_one, hin, odd_step v hv]
          omega
        | succ i =>
          rw [hstep]
          exact le_trans (by rw [hin, ← hmid]; omega) (hmin i (by omega))

theorem even_run (K v : ℕ) : collatzStep^[K] (2 ^ K * v) = v := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Function.iterate_succ_apply, pow_succ,
      show 2 ^ K * 2 * v = 2 * (2 ^ K * v) by ring, even_step, ih]

theorem even_run_prefix (K v i : ℕ) (hi : i ≤ K) :
    collatzStep^[i] (2 ^ K * v) = 2 ^ (K - i) * v := by
  have h : 2 ^ K * v = 2 ^ i * (2 ^ (K - i) * v) := by
    conv_lhs => rw [← Nat.add_sub_of_le hi, pow_add, mul_assoc]
  rw [h, even_run]

theorem even_run_before (K v i : ℕ) (hi : i < K) :
    2 * v ≤ collatzStep^[i] (2 ^ K * v) := by
  rw [even_run_prefix K v i hi.le]
  obtain ⟨d, hd⟩ : ∃ d : ℕ, K - i = d + 1 := ⟨K - i - 1, by omega⟩
  rw [hd, pow_succ]
  have hp_pos : 0 < (2 : ℕ) ^ d := by positivity
  have hp : 1 ≤ 2 ^ d := by omega
  calc
    2 * v = (1 * 2) * v := by simp
    _ ≤ (2 ^ d * 2) * v :=
      Nat.mul_le_mul_right v (Nat.mul_le_mul_right 2 hp)

end ResidueRun


namespace ResidueRun

private theorem solveAffine (a b c m : ℕ) (hm : 0 < m) (ha : a.Coprime m) :
    ∃ x : ℕ, a * x + b ≡ c [MOD m] := by
  let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let t : ZMod m := (a : ZMod m)⁻¹ * ((c : ZMod m) - b)
  refine ⟨t.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [t]
  rw [← mul_assoc, ZMod.coe_mul_inv_eq_one a ha, one_mul, sub_add_cancel]

theorem progression (a b r L K B : ℕ) (ha : Odd a) :
    ∃ q₀ M : ℕ, B ≤ q₀ ∧ 0 < M ∧ ∀ j : ℕ,
      let q := q₀ + M*j
      (256*q+r)%9=5 ∧ ∃ y v : ℕ, a*q+b+1=2^L*y ∧ 3^L*y=2^K*v+1 := by
  have hp (n : ℕ) : 0 < (2 : ℕ)^n := by positivity
  have h3 : (3 : ℕ).Coprime 2 := by decide
  obtain ⟨u, hu⟩ := solveAffine (3^L) 0 1 (2^K) (hp K) ((h3.pow_left L).pow_right K)
  rw [add_zero] at hu
  obtain ⟨s, hs⟩ := solveAffine a (b+1) (2^L*u) (2^(L+K)) (hp (L+K))
    (ha.coprime_two_right.pow_right (L+K))
  obtain ⟨t, ht⟩ := solveAffine 256 r 5 9 (by decide) (by decide)
  have h9 : (9 : ℕ).Coprime 2 := by decide
  obtain ⟨q, hq9, hq2⟩ := Nat.chineseRemainder (h9.pow_right (L+K)) t s
  let M := 9 * 2^(L+K)
  have hM : 0 < M := by dsimp [M]; positivity
  have hshift (m : ℕ) (hd : m ∣ M) (j : ℕ) : q + M * B + M * j ≡ q [MOD m] := by
    have hk (k : ℕ) : M * k ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (hd.mul_right k)
    simpa using (Nat.ModEq.rfl.add (hk B)).add (hk j)
  have hB : B ≤ q + M * B := by
    have h := Nat.mul_le_mul_right B (show 1 ≤ M by omega)
    simp only [one_mul] at h
    omega
  refine ⟨q + M*B, M, hB, hM, fun j => ?_⟩
  dsimp only
  let x := q + M*B + M*j
  change (256*x+r)%9=5 ∧ ∃ y v : ℕ, a*x+b+1=2^L*y ∧ 3^L*y=2^K*v+1
  have hx9 : x ≡ t [MOD 9] := (hshift 9 (dvd_mul_right _ _) j).trans hq9
  have hx2 : x ≡ s [MOD 2^(L+K)] := (hshift _ (dvd_mul_left _ _) j).trans hq2
  refine ⟨Nat.mod_eq_of_modEq (((hx9.mul_left 256).add_right r).trans ht) (by decide), ?_⟩
  have hxy : a*x+b+1 ≡ 2^L*u [MOD 2^(L+K)] := by
    simpa only [Nat.add_assoc] using (((hx2.mul_left a).add_right (b+1)).trans hs)
  have hd : 2^L ∣ a*x+b+1 := by
    rw [pow_add] at hxy
    exact (hxy.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  obtain ⟨y, hy⟩ := hd
  have hyv : y ≡ u [MOD 2^K] := by
    rw [hy, pow_add] at hxy
    exact Nat.ModEq.mul_left_cancel' (Nat.ne_of_gt (hp L)) hxy
  have hv : 3^L*y ≡ 1 [MOD 2^K] := (hyv.mul_left _).trans hu
  have hY : 0 < y := by
    by_contra! hn
    have : y = 0 := by omega
    simp [this] at hy
  have h3y : 1 ≤ 3^L*y := Nat.one_le_of_lt (by positivity)
  obtain ⟨v, hv'⟩ := (Nat.modEq_iff_dvd' h3y).mp hv.symm
  exact ⟨y, v, hy, by omega⟩

end ResidueRun


namespace ResidueRun

/-- The last halving can be chosen so the final slope is strictly between
one half and one times the initial slope. Parity rules out equality. -/
theorem scale (a L : ℕ) (ha : Odd a) (ha' : 256 ≤ a) :
    ∃ m : ℕ, let D := 2 ^ L * 2 ^ (m + 1)
      3 ^ L * a < 256 * D ∧ 256 * D < 2 * (3 ^ L * a) := by
  let x := 3 ^ L * a
  let base := 256 * 2 ^ L
  have hbase : base ≤ x := by
    simpa [base, x, mul_comm] using Nat.mul_le_mul ha' (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) L)
  have hex : ∃ k : ℕ, x < base * 2 ^ k := by
    refine ⟨x, (show x < 2 ^ x from Nat.lt_two_pow_self).trans_le ?_⟩
    have hb : 0 < base := by dsimp [base]; positivity
    simpa using Nat.mul_le_mul_right (2 ^ x) hb
  have hk := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra! hn
    have hz : Nat.find hex = 0 := by omega
    rw [hz, pow_zero, mul_one] at hk
    exact (not_lt_of_ge hbase) hk
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hprev : base * 2 ^ m ≤ x :=
    Nat.le_of_not_gt (Nat.find_min hex (show m < Nat.find hex by omega))
  have hodd : x % 2 = 1 := Nat.odd_iff.mp (((show Odd (3 : ℕ) by decide).pow).mul ha)
  have heven : (base * 2 ^ m) % 2 = 0 := by
    change (256 * 2 ^ L * 2 ^ m) % 2 = 0
    rw [mul_assoc]
    omega
  have hprev' : base * 2 ^ m < x := by omega
  refine ⟨m, ?_⟩
  change x < 256 * (2 ^ L * 2 ^ (m + 1)) ∧ 256 * (2 ^ L * 2 ^ (m + 1)) < 2 * x
  rw [← mul_assoc]
  change x < base * 2 ^ (m + 1) ∧ base * 2 ^ (m + 1) < 2 * x
  rw [hm] at hk
  refine ⟨hk, ?_⟩
  rw [pow_succ, ← mul_assoc, mul_comm (base * 2 ^ m) 2]
  omega

end ResidueRun



namespace ResidueRun

/-- Strict slope inequalities dominate the constant terms for sufficiently large q. -/
theorem sandwich (A D c e r q v : ℕ) (hD : 0 < D)
    (hlo : A < 256*D) (hhi : 256*D < 2*A)
    (hq : c+D*r+2*e+2 ≤ q) (heq : D*v+e=A*q+c) :
    v < 256*q+r ∧ 256*q+r ≤ 2*v := by
  have lo := Nat.mul_le_mul_right q (show A+1 ≤ 256*D by omega)
  have hi := Nat.mul_le_mul_right q (show 256*D+1 ≤ 2*A by omega)
  have h₁ : D*v < D*(256*q+r) := by
    calc
      D*v ≤ A*q+c := by omega
      _ < (A+1)*q := by rw [add_mul, one_mul]; omega
      _ ≤ (256*D)*q := lo
      _ ≤ D*(256*q+r) := by rw [mul_add]; nlinarith only [Nat.zero_le (D*r)]
  have h₂ : D*(256*q+r) ≤ D*(2*v) := by
    have hs : (256*D)*q+q ≤ 2*(A*q) := by simpa only [add_mul,one_mul,mul_assoc] using hi
    have he : D*(256*q+r) = (256*D)*q + D*r := by ring
    rw [he, show D*(2*v)=2*(D*v) by ring]
    omega
  exact ⟨Nat.lt_of_mul_lt_mul_left h₁, Nat.le_of_mul_le_mul_left h₂ hD⟩

end ResidueRun


open Function CollatzConjecture

namespace ResidueRun

/-- In each of the nineteen residual classes, an infinite arithmetic progression
has the same finite first strict descent, later than any prescribed horizon. -/
theorem delayed_first_descent {r : ℕ}
    (hr : r ∈ ([27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255] : List ℕ))
    (B : ℕ) : ∃ n₀ d k : ℕ, 0 < d ∧ B < k ∧ ∀ j : ℕ,
      let n := n₀+d*j
      1 < n ∧ n%9=5 ∧ n%256=r ∧ collatzStep^[k] n < n ∧
        ∀ i < k, n ≤ collatzStep^[i] n := by
  obtain ⟨p,a,b,ha,ha',_,hp⟩ := ResidueRun.prefix hr
  let L := B+1
  obtain ⟨m,hscale⟩ := scale a L ha ha'
  let K := m+1
  let D := 2^L*2^K
  let c := 3^L*(b+1)
  obtain ⟨q₀,M,hq₀,hM,hprog⟩ := progression a b r L K (c+D*r+2*2^L+2) ha
  refine ⟨256*q₀+r,256*M,p+2*L+K,by positivity,by dsimp [L,K]; omega,?_⟩
  intro j
  dsimp only
  let q := q₀+M*j
  let n := 256*q+r
  rw [show 256*q₀+r+256*M*j=n by dsimp [q,n]; ring]
  obtain ⟨h9,y,v,hy,hv⟩ := hprog j
  change a*q+b+1=2^L*y at hy
  have hypos : 0 < y := by
    by_contra! hz
    simp [show y=0 by omega] at hy
  -- Clear the powers of two to compare the tail endpoint v with the seed.
  have hpar : D*v+2^L=(3^L*a)*q+c := by
    calc
      D*v+2^L = 2^L*(2^K*v+1) := by dsimp [D]; ring
      _ = 3^L*(2^L*y) := by rw [← hv]; ring
      _ = _ := by rw [← hy]; dsimp [c]; ring
  have hq : c+D*r+2*2^L+2 ≤ q := hq₀.trans (Nat.le_add_right _ _)
  obtain ⟨hdrop,hbefore⟩ := sandwich _ D c _ r q v (by dsimp [D]; positivity)
    hscale.1 hscale.2 hq hpar
  have hstart : a*q+b = 2^L*y-1 := by omega
  obtain ⟨hend,hmin⟩ := odd_run L y hypos
  have hev : 3^L*y-1=2^K*v := by omega
  have hp' : collatzStep^[p] n=2^L*y-1 := (hp q).1.trans hstart
  have htail : collatzStep^[2*L+p] n=2^K*v := by
    rw [iterate_add_apply, hp', hend, hev]
  have hrbound : r < 256 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    omega
  refine ⟨by dsimp [n]; omega,h9,by dsimp [n]; simp [Nat.add_mod, Nat.mod_eq_of_lt hrbound],
    ?_,?_⟩
  · rw [show p+2*L+K=K+(2*L+p) by omega,iterate_add_apply,htail,even_run]
    exact hdrop
  · intro i hi
    by_cases hip : i ≤ p
    · exact (hp q).2 i hip
    by_cases him : i ≤ p+2*L
    · have hlower : n ≤ 2^L*y-1 := by rw [← hp']; exact (hp q).2 p le_rfl
      rw [show i=(i-p)+p by omega,iterate_add_apply,hp']
      exact hlower.trans (hmin _ (by omega))
    · rw [show i=(i-(2*L+p))+(2*L+p) by omega,iterate_add_apply,htail]
      exact hbefore.trans (even_run_before _ _ _ (by omega))

end ResidueRun

#print axioms ResidueRun.delayed_first_descent
