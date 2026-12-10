import OMAReductions.R_mo_491716_R1

open Finset Polynomial OMA.S_mo_491716

namespace OMA.BellProjective

/-- A digit-weighted exponent can be tested by comparing the two products
obtained by centering its exponents at any common value. -/
theorem centered_digit_product_dvd_iff {p : ℕ} [Fact p.Prime]
    (d : Fin p → ℕ) (m : ℕ) :
    (X^p-X-1 : (ZMod p)[X]) ∣ X^(∑ i, d i * p^i.val)-1 ↔
      (X^p-X-1 : (ZMod p)[X]) ∣
        (∏ i : Fin p, (X + C (i.val : ZMod p))^(d i-m)) -
        (∏ i : Fin p, (X + C (i.val : ZMod p))^(m-d i)) := by
  let A : (ZMod p)[X] := X^p-X-1
  let irr : Fact (Irreducible A) := ⟨artin_irreducible p⟩
  let K := AdjoinRoot A
  let θ : K := AdjoinRoot.root A
  let : CharP K p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have root : aeval θ A = 0 := by
    change aeval (AdjoinRoot.root A) A = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have orbit : θ^p = θ+1 := by
    have h := root
    simp only [A, map_sub, map_pow, aeval_X, map_one] at h
    linear_combination h
  have θne : θ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (Fact.out : p.Prime).ne_zero, zero_add] at orbit
    exact zero_ne_one orbit
  have geom : ∑ i : Fin p, p^i.val = Q p := by
    rw [Fin.sum_univ_eq_sum_range, Q_eq_geom]
  have norm : θ^(Q p) = 1 := orderOf_dvd_iff_pow_eq_one.mp (norm_order p orbit).1
  let e (f : Fin p → ℕ) := ∑ i, f i * p^i.val
  let P (f : Fin p → ℕ) : (ZMod p)[X] := ∏ i : Fin p, (X + C (i.val : ZMod p))^(f i)
  have evalP (f : Fin p → ℕ) : aeval θ (P f) = θ^(e f) := by
    simp only [P, map_prod, map_pow, map_add, aeval_X, map_natCast, e]
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_comm, pow_mul, frob_iter orbit]
  let pos (i : Fin p) := d i - m
  let neg (i : Fin p) := m - d i
  have balance : e d + e neg = m * Q p + e pos := by
    rw [← geom, Finset.mul_sum]
    simp only [e, ← Finset.sum_add_distrib, ← Nat.add_mul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    dsimp [pos, neg]
    omega
  have eval_balance : θ^(e d) * θ^(e neg) = θ^(e pos) := by
    rw [← pow_add, balance, pow_add, Nat.mul_comm m (Q p), pow_mul, norm, one_pow, one_mul]
  change A ∣ X^(e d)-1 ↔ A ∣ P pos - P neg
  rw [← irr.out.dvd_iff_aeval_eq_zero (q:=X^(e d)-1) root,
      ← irr.out.dvd_iff_aeval_eq_zero (q:=P pos-P neg) root]
  simp only [map_sub, map_pow, aeval_X, map_one, evalP, sub_eq_zero]
  constructor
  · intro h
    simpa only [h, one_mul] using eval_balance.symm
  · intro h
    apply mul_right_cancel₀ (pow_ne_zero (e neg) θne)
    rw [eval_balance, h, one_mul]

end OMA.BellProjective
