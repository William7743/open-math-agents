import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.Fin
import Lean.Elab.Tactic.Omega

/-!
# Binary carry bounds for factorial divisibility

We formalize the bound in Eric Li, *Prime-Power Rarefaction and a Density-One Lower Bound for
Erdős Problem 400*, arXiv:2606.23661v2, Lemma 3.2, and the resulting finite inequality used
in the proof of Theorem 1.2. Legendre's floor sums give the carry bound one modulus at a time.
-/

open scoped BigOperators
open Nat Finset

namespace OMAErdos400.Carries

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- For a positive modulus, the quotient of the sum exceeds the sum of the quotients
by at most the number of summands minus one. -/
theorem floor_sum_bounds {k d : ℕ} (a : Fin k → ℕ) (hd : 0 < d) :
    (∑ i, a i / d) ≤ (∑ i, a i) / d ∧
      (∑ i, a i) / d ≤ (∑ i, a i / d) + (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
      have hsplit : (∑ i, a i) = d * (∑ i, a i / d) + ∑ i, a i % d := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => (Nat.div_add_mod (a i) d).symm)
      have hrem : (∑ i, a i % d) < (k + 1) * d := by
        calc
          (∑ i, a i % d) < ∑ _i : Fin (k + 1), d := by
            exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
              (fun i _ => Nat.mod_lt (a i) hd)
          _ = (k + 1) * d := by simp
      have hlo : (∑ i, a i / d) ≤ (∑ i, a i) / d := by
        apply (Nat.le_div_iff_mul_le hd).2
        rw [Nat.mul_comm, hsplit]
        exact Nat.le_add_right _ _
      have hhi : (∑ i, a i) / d < (∑ i, a i / d) + (k + 1) := by
        apply (Nat.div_lt_iff_lt_mul hd).2
        rw [Nat.add_mul, Nat.mul_comm (∑ i, a i / d) d, hsplit]
        exact Nat.add_lt_add_left hrem _
      exact ⟨hlo, by omega⟩

/-- The binary valuation bound in Li's Lemma 3.2, in factorial form. -/
theorem factorial_valuation_le_sum_add_carries {k : ℕ} (a : Fin k → ℕ) :
    padicValNat 2 ((∑ i, a i)!) ≤
      (∑ i, padicValNat 2 ((a i)!)) + (k - 1) * Nat.log 2 (∑ i, a i) := by
  let S := ∑ i, a i
  let L := Nat.log 2 S
  change padicValNat 2 (S !) ≤ (∑ i, padicValNat 2 ((a i)!)) + (k - 1) * L
  have hlog (i : Fin k) : Nat.log 2 (a i) < L + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  rw [padicValNat_factorial (p := 2) (Nat.lt_succ_self L)]
  simp_rw [padicValNat_factorial (p := 2) (hlog _)]
  rw [Finset.sum_comm (s := Finset.univ)]
  calc
    (∑ j ∈ Finset.Ico 1 (L + 1), S / 2 ^ j)
        ≤ ∑ j ∈ Finset.Ico 1 (L + 1), ((∑ i, a i / 2 ^ j) + (k - 1)) :=
      Finset.sum_le_sum (fun j _ => (floor_sum_bounds a (pow_pos (by decide : 0 < (2 : ℕ)) j)).2)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [Nat.card_Ico, smul_eq_mul, Nat.mul_comm]

private theorem legendre_two (m : ℕ) : m = padicValNat 2 (m !) + (Nat.digits 2 m).sum := by
  have h : 1 * padicValNat 2 (m !) = m - (Nat.digits 2 m).sum :=
    sub_one_mul_padicValNat_factorial (p := 2) m
  have hle := Nat.digit_sum_le 2 m
  omega

/-- The binary digit sum lost in addition is at most the per-level carry bound
times the number of levels that can carry. -/
theorem sum_binary_digit_sum_le {k : ℕ} (a : Fin k → ℕ) :
    (∑ i, (Nat.digits 2 (a i)).sum) ≤ (Nat.digits 2 (∑ i, a i)).sum +
      (k - 1) * Nat.log 2 (∑ i, a i) := by
  have hsplit : (∑ i, a i) =
      (∑ i, padicValNat 2 ((a i)!)) + (∑ i, (Nat.digits 2 (a i)).sum) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => legendre_two (a i))
  have hsum := legendre_two (∑ i, a i)
  have hcarry := factorial_valuation_le_sum_add_carries a
  omega

private theorem binary_digit_sum_add_le (m n : ℕ) :
    (Nat.digits 2 (m + n)).sum ≤ (Nat.digits 2 m).sum + (Nat.digits 2 n).sum := by
  let L := Nat.log 2 (m + n) + 1
  have hmn : Nat.log 2 (m + n) < L := Nat.lt_succ_self _
  have hm : Nat.log 2 m < L :=
    lt_of_le_of_lt (Nat.log_mono_right (Nat.le_add_right m n)) hmn
  have hn : Nat.log 2 n < L :=
    lt_of_le_of_lt (Nat.log_mono_right (Nat.le_add_left n m)) hmn
  have hvaluation : padicValNat 2 (m !) + padicValNat 2 (n !) ≤
      padicValNat 2 ((m + n)!) := by
    rw [padicValNat_factorial (p := 2) hm, padicValNat_factorial (p := 2) hn,
      padicValNat_factorial (p := 2) hmn, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    let a : Fin 2 → ℕ := fun i => if i = 0 then m else n
    simpa [a, Fin.sum_univ_two] using (floor_sum_bounds a (pow_pos (by decide : 0 < (2 : ℕ)) j)).1
  have hm' := legendre_two m
  have hn' := legendre_two n
  have hmn' := legendre_two (m + n)
  omega

/-- The finite carry inequality in Li's proof of Theorem 1.2. -/
theorem excess_le_carries_add_binary_digit_sum {k n : ℕ} (a : Fin k → ℕ)
    (hbelow : n ≤ ∑ i, a i) (hdvd : (∏ i, (a i)!) ∣ n !) :
    (∑ i, a i) - n ≤ (k - 1) * Nat.log 2 (∑ i, a i) +
      (Nat.digits 2 ((∑ i, a i) - n)).sum := by
  have hpow : 2 ^ (∑ i, padicValNat 2 ((a i)!)) ∣ n ! := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun _ _ => pow_padicValNat_dvd)).trans hdvd
  have hv : (∑ i, padicValNat 2 ((a i)!)) ≤ padicValNat 2 (n !) :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero n)).1 hpow
  have hcarry := factorial_valuation_le_sum_add_carries a
  have hS := legendre_two (∑ i, a i)
  have hn := legendre_two n
  have hadd := binary_digit_sum_add_le n ((∑ i, a i) - n)
  rw [Nat.add_sub_of_le hbelow] at hadd
  omega

end OMAErdos400.Carries

#print axioms OMAErdos400.Carries.floor_sum_bounds
#print axioms OMAErdos400.Carries.factorial_valuation_le_sum_add_carries
#print axioms OMAErdos400.Carries.sum_binary_digit_sum_le
#print axioms OMAErdos400.Carries.excess_le_carries_add_binary_digit_sum
