import OMAReductions.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1
-- Credit: @William7743
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Digit sums and thresholds for Erdős problem 400

The factorial divisibility criterion is the valuation form of the digit criterion
in Eric Li, [*Prime-Power Rarefaction and a Density-One Lower Bound for Erdős
Problem 400*, Lemma 3.1](https://arxiv.org/html/2606.23661v2#S3).
We impose the coordinate bound and need only primes at most `n`. Attainment of
`Erdos400.g` then gives an equivalent existential formulation of each power threshold.
-/

open scoped BigOperators

namespace DigitPack

theorem box_of_dvd {k n : ℕ} {a : Fin k → ℕ} (hn : 2 ≤ n)
    (h : (∏ i, (a i).factorial) ∣ n.factorial) : ∀ i, a i ≤ n := by
  intro i
  have hi : (a i).factorial ∣ n.factorial :=
    (Finset.dvd_prod_of_mem (fun j : Fin k => (a j).factorial) (Finset.mem_univ i)).trans h
  have hle := Nat.le_of_dvd (Nat.factorial_pos n) hi
  exact le_of_not_gt fun hlt => (not_lt_of_ge hle) (Nat.factorial_lt_of_lt (by omega) hlt)

private theorem digit_iff_factorization {k n p : ℕ} (a : Fin k → ℕ) (hp : p.Prime) :
    (∑ i, (a i - (Nat.digits p (a i)).sum)) ≤ n - (Nat.digits p n).sum ↔
      (∏ i, (a i).factorial).factorization p ≤ n.factorial.factorization p := by
  simp_rw [← Nat.sub_one_mul_factorization_factorial hp]
  rw [← Finset.mul_sum, Nat.factorization_prod_apply (fun i _ => Nat.factorial_ne_zero (a i))]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.sub_pos_of_lt hp.one_lt),
    Nat.mul_le_mul_left (p - 1)⟩

private theorem dvd_iff_digits {k n : ℕ} (a : Fin k → ℕ) (hn : 2 ≤ n) :
    (∏ i, (a i).factorial) ∣ n.factorial ↔
      (∀ i, a i ≤ n) ∧
      (∀ p : ℕ, p.Prime → p ≤ n →
        (∑ i, (a i - (Nat.digits p (a i)).sum)) ≤ n - (Nat.digits p n).sum) := by
  have hne : (∏ i, (a i).factorial) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (a i)
  have hcriterion := Nat.factorization_prime_le_iff_dvd hne (Nat.factorial_ne_zero n)
  constructor
  · intro h
    exact ⟨box_of_dvd hn h, fun p hp _ => (digit_iff_factorization a hp).mpr (hcriterion.mpr h p hp)⟩
  · rintro ⟨hbox, hdigit⟩
    apply hcriterion.mp
    intro p hp
    by_cases hpn : p ≤ n
    · exact (digit_iff_factorization a hp).mp (hdigit p hp hpn)
    · rw [Nat.factorization_prod_apply (fun i _ => Nat.factorial_ne_zero (a i))]
      rw [Finset.sum_eq_zero (fun i _ =>
        Nat.factorization_factorial_eq_zero_of_lt ((hbox i).trans_lt (lt_of_not_ge hpn)))]
      exact Nat.zero_le _

private theorem excess_bdd {k n : ℕ} (hn : 2 ≤ n) :
    BddAbove {((∑ i, a i) - n) | (a : Fin k → ℕ) (_ : (∏ i, (a i).factorial) ∣ n.factorial)} := by
  refine ⟨k * n, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  calc
    (∑ i, a i) - n ≤ ∑ i, a i := Nat.sub_le ..
    _ ≤ ∑ _ : Fin k, n := Finset.sum_le_sum fun i _ => box_of_dvd hn ha i
    _ = k * n := by simp

theorem excess_attained {k n : ℕ} (hn : 2 ≤ n) :
    ∃ a : Fin k → ℕ, (∏ i, (a i).factorial) ∣ n.factorial ∧
      (∑ i, a i) - n = Erdos400.g k n := by
  let values := {((∑ i, a i) - n) |
    (a : Fin k → ℕ) (_ : (∏ i, (a i).factorial) ∣ n.factorial)}
  have hnonempty : values.Nonempty := ⟨0, fun _ => 0, by simp, by simp⟩
  obtain ⟨bound, hbound⟩ := excess_bdd (k := k) hn
  have hfinite : values.Finite := (Finset.Iic bound).finite_toSet.subset fun x hx => by
    simpa using hbound hx
  obtain ⟨a, ha, heq⟩ := hnonempty.csSup_mem hfinite
  exact ⟨a, ha, heq⟩

theorem hit_iff (k n q t : ℕ) (hn : 2 ≤ n) :
    (n^t ≤ 2^(q * Erdos400.g k n)) ↔ ∃ a : Fin k → ℕ,
      (∀ i, a i ≤ n) ∧
      (∀ p : ℕ, p.Prime → p ≤ n →
        (∑ i, (a i - (Nat.digits p (a i)).sum)) ≤ n - (Nat.digits p n).sum) ∧
      n^t ≤ 2^(q*((∑ i, a i)-n)) := by
  constructor
  · intro h
    obtain ⟨a, ha, heq⟩ := excess_attained (k := k) hn
    obtain ⟨hbox, hdigits⟩ := (dvd_iff_digits a hn).mp ha
    exact ⟨a, hbox, hdigits, by simpa only [heq] using h⟩
  · rintro ⟨a, hbox, hdigits, h⟩
    have ha := (dvd_iff_digits a hn).mpr ⟨hbox, hdigits⟩
    have hle : (∑ i, a i) - n ≤ Erdos400.g k n := by
      unfold Erdos400.g
      exact le_csSup (excess_bdd hn) ⟨a, ha, rfl⟩
    exact h.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left q hle))

end DigitPack

theorem OMA.solution : OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1.H1 := DigitPack.hit_iff
