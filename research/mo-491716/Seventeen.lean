import OMAReductions.R_mo_491716_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic.NormNum.Prime

open Polynomial OMA.S_mo_491716

namespace OMA.R_mo_491716_R1

private theorem binary_pow {M : Type*} [Monoid M] (k : ℕ) (a : M) :
    npowBinRec k a = a ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem certify_prime (n a : ℕ) (fs : List ℕ)
    (hprod : fs.prod = n - 1) (hp : ∀ q ∈ fs, Nat.Prime q)
    (hpow : npowBinRec (n - 1) (a : ZMod n) = 1)
    (hproper : ∀ q ∈ fs, npowBinRec ((n - 1) / q) (a : ZMod n) ≠ 1) :
    Nat.Prime n := by
  apply lucas_primality n (a : ZMod n) (by simpa only [binary_pow] using hpow)
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨f, hf, hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hp f hf)).mp hdiv
  simpa only [binary_pow] using hproper _ hf

private theorem prime_10949 : Nat.Prime 10949 := by
  refine certify_prime _ 2 [2, 2, 7, 17, 23] (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_1749233 : Nat.Prime 1749233 := by
  refine certify_prime _ 3 [2, 2, 2, 2, 17, 59, 109] (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem prime_2699538733 : Nat.Prime 2699538733 := by
  refine certify_prime _ 2 [2, 2, 3, 3, 3, 11, 17, 349, 383] (by decide) ?_ (by decide) ?_
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem q17_factorization : Q 17 = 10949 * 1749233 * 2699538733 := by
  decide

private theorem q17_prime_divisor {ℓ : ℕ} (hℓ : ℓ.Prime) (hd : ℓ ∣ Q 17) :
    ℓ = 10949 ∨ ℓ = 1749233 ∨ ℓ = 2699538733 := by
  rw [q17_factorization] at hd
  rcases hℓ.dvd_mul.mp hd with hab | hc
  · rcases hℓ.dvd_mul.mp hab with ha | hb
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ prime_10949).mp ha)
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hℓ prime_1749233).mp hb))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hℓ prime_2699538733).mp hc))

/-- None of the prime factors of `Q 17` occurs with multiplicity two. -/
theorem q17_not_prime_square {ℓ : ℕ} (hℓ : ℓ.Prime) : ¬ ℓ ^ 2 ∣ Q 17 := by
  intro hs
  have hd := (pow_dvd_pow ℓ (by decide : 1 ≤ 2)).trans hs
  rw [pow_one] at hd
  rcases q17_prime_divisor hℓ hd with rfl | rfl | rfl
  all_goals
    rw [q17_factorization] at hs
    revert hs
    decide

/-- Only the three certified polynomial remainders are needed for H1 at 17. -/
theorem h1_at_seventeen
    (h10949 : ¬ (X^17-X-1 : (ZMod 17)[X]) ∣ X^4722122236541789-1)
    (h1749233 : ¬ (X^17-X-1 : (ZMod 17)[X]) ∣ X^29557249587617-1)
    (h2699538733 : ¬ (X^17-X-1 : (ZMod 17)[X]) ∣ X^19152352117-1)
    (ℓ k u : ℕ) (hℓ : ℓ.Prime) (hq : Q 17 = ℓ^(k+1)*u) :
    ¬ (X^17-X-1 : (ZMod 17)[X]) ∣ X^u-1 := by
  have hd : ℓ ∣ Q 17 := by
    rw [hq, pow_succ', Nat.mul_assoc]
    exact dvd_mul_right _ _
  have hk : k = 0 := by
    by_contra hne
    apply q17_not_prime_square hℓ
    rw [hq]
    exact (pow_dvd_pow ℓ (by omega : 2 ≤ k+1)).trans (dvd_mul_right _ _)
  subst k
  simp only [Nat.zero_add, pow_one] at hq
  have hu : Q 17 / ℓ = u := by rw [hq, Nat.mul_div_cancel_left _ hℓ.pos]
  rw [← hu]
  rcases q17_prime_divisor hℓ hd with rfl | rfl | rfl
  · rw [show Q 17 / 10949 = 4722122236541789 by decide]
    exact h10949
  · rw [show Q 17 / 1749233 = 29557249587617 by decide]
    exact h1749233
  · rw [show Q 17 / 2699538733 = 19152352117 by decide]
    exact h2699538733

private theorem irreducible_from_power_test {p : ℕ} [Fact p.Prime]
    (ht : ∀ ℓ k u : ℕ, ℓ.Prime → Q p = ℓ ^ (k + 1) * u →
      ¬ (X^p-X-1 : (ZMod p)[X]) ∣ X^u-1) :
    Irreducible (X^(Q p)-X-1 : (ZMod p)[X]) := by
  refine OMA.BellProjective.irreducible_of_prime_tests (p := p) ?_
  intro ℓ hℓ hd
  exact ht ℓ 0 (Q p / ℓ) hℓ
    (by simpa only [Nat.zero_add, pow_one] using (Nat.mul_div_cancel' hd).symm)

private theorem primeSeventeenFact : Fact (Nat.Prime 17) := ⟨by norm_num⟩

set_option maxRecDepth 8192 in
/-- The three polynomial remainders suffice for the prime-order criterion at 17. -/
private def irreducibleAtSeventeenProof
    (h10949 : ¬ (X^17-X-1 : (ZMod 17)[X]) ∣ X^4722122236541789-1)
    (h1749233 : ¬ (X^17-X-1 : (ZMod 17)[X]) ∣ X^29557249587617-1)
    (h2699538733 : ¬ (X^17-X-1 : (ZMod 17)[X]) ∣ X^19152352117-1) :=
  @irreducible_from_power_test 17 primeSeventeenFact
    (h1_at_seventeen h10949 h1749233 h2699538733)

theorem irreducible_at_seventeen : type_of% irreducibleAtSeventeenProof :=
  irreducibleAtSeventeenProof

end OMA.R_mo_491716_R1

#print axioms OMA.R_mo_491716_R1.h1_at_seventeen


#print axioms OMA.R_mo_491716_R1.irreducible_at_seventeen
#check OMA.R_mo_491716_R1.irreducible_at_seventeen


