import FormalConjectures.ErdosProblems.«367»

/-! The cube threshold for the 2-full parts of three consecutive integers. -/

open Filter

namespace Erdos367

/-- A positive integer is powerful when every prime in its factorization has exponent at least two. -/
def Powerful (m : ℕ) : Prop :=
  0 < m ∧ ∀ p ∈ m.factorization.support, 2 ≤ m.factorization p

private theorem full_factorization_product {m : ℕ} (hm : 0 < m) :
    (∏ p ∈ m.factorization.support, p ^ m.factorization p) = m :=
  Nat.prod_factorization_pow_eq_self hm.ne'

theorem B_dvd {r m : ℕ} (hm : 0 < m) : B r m ∣ m := by
  calc
    B r m ∣ ∏ p ∈ m.factorization.support, p ^ m.factorization p :=
      Finset.prod_dvd_prod_of_subset _ _ _
        (Finset.filter_subset (fun p => r ≤ m.factorization p) _)
    _ = m := full_factorization_product hm

private theorem twice_le_of_dvd_of_ne {a m : ℕ} (h : a ∣ m) (hm : 0 < m)
    (hne : a ≠ m) : 2 * a ≤ m := by
  obtain ⟨q, hq⟩ := h
  have hq2 : 2 ≤ q := by
    by_contra! hlt
    interval_cases q <;> simp_all
  rw [hq, Nat.mul_comm 2 a]
  exact Nat.mul_le_mul_left a hq2

theorem twice_B_le_of_ne {r m : ℕ} (hm : 0 < m) (hne : B r m ≠ m) :
    2 * B r m ≤ m :=
  twice_le_of_dvd_of_ne (B_dvd hm) hm hne

theorem B_two_eq_iff_powerful {m : ℕ} (hm : 0 < m) : B 2 m = m ↔ Powerful m := by
  classical
  constructor
  · intro hB
    refine ⟨hm, ?_⟩
    intro p hp
    by_contra! hlt
    let s := m.factorization.support.filter (fun q => 2 ≤ m.factorization q)
    have hps : p ∉ s := by simp [s, hlt.not_ge]
    have hins : insert p s ⊆ m.factorization.support := by
      exact Finset.insert_subset hp (Finset.filter_subset _ _)
    have hdvd : p ^ m.factorization p * B 2 m ∣ m := by
      calc
        p ^ m.factorization p * B 2 m =
            ∏ q ∈ insert p s, q ^ m.factorization q := by
          rw [Finset.prod_insert hps]
          rfl
        _ ∣ ∏ q ∈ m.factorization.support, q ^ m.factorization q :=
          Finset.prod_dvd_prod_of_subset _ _ _ hins
        _ = m := full_factorization_product hm
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    have hexp : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    have hpow : 2 ≤ p ^ m.factorization p := by
      have heq : m.factorization p = 1 := by omega
      simpa [heq] using hpp.two_le
    have hle := Nat.mul_le_mul_right m hpow
    rw [hB] at hdvd
    have hle' := Nat.le_of_dvd hm hdvd
    omega
  · rintro ⟨_, h⟩
    unfold B
    rw [Finset.filter_eq_self.mpr h]
    exact full_factorization_product hm

/-- For `n ≥ 4`, the product of the three 2-full parts exceeds `n ^ 3` exactly
when all three consecutive integers are powerful. -/
theorem triple_gt_cube_iff_powerful {n : ℕ} (hn : 4 ≤ n) :
    n ^ 3 < B 2 n * B 2 (n + 1) * B 2 (n + 2) ↔
      Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2) := by
  have hn0 : 0 < n := by omega
  have hn1 : 0 < n + 1 := by omega
  have hn2 : 0 < n + 2 := by omega
  have ha := Nat.le_of_dvd hn0 (B_dvd (r := 2) hn0)
  have hb := Nat.le_of_dvd hn1 (B_dvd (r := 2) hn1)
  have hc := Nat.le_of_dvd hn2 (B_dvd (r := 2) hn2)
  have hpair : (n + 1) * (n + 2) ≤ 2 * n * n := by
    nlinarith [Nat.mul_le_mul_left n hn]
  have hfull : n * (n + 1) * (n + 2) ≤ 2 * n ^ 3 := by
    convert Nat.mul_le_mul_left n hpair using 1 <;> ring
  rw [← B_two_eq_iff_powerful hn0, ← B_two_eq_iff_powerful hn1,
    ← B_two_eq_iff_powerful hn2]
  constructor
  · intro ht
    have htwice : 2 * n ^ 3 < 2 * (B 2 n * B 2 (n + 1) * B 2 (n + 2)) := by omega
    refine ⟨?_, ?_, ?_⟩
    · by_contra hne
      have hbound := Nat.mul_le_mul
        (Nat.mul_le_mul (twice_B_le_of_ne hn0 hne) hb) hc
      rw [mul_assoc 2, mul_assoc 2] at hbound
      omega
    · by_contra hne
      have hbound := Nat.mul_le_mul
        (Nat.mul_le_mul ha (twice_B_le_of_ne hn1 hne)) hc
      have hbound' : 2 * (B 2 n * B 2 (n + 1) * B 2 (n + 2)) ≤
          n * (n + 1) * (n + 2) := by
        convert hbound using 1; ring
      omega
    · by_contra hne
      have hbound := Nat.mul_le_mul (Nat.mul_le_mul ha hb) (twice_B_le_of_ne hn2 hne)
      have hbound' : 2 * (B 2 n * B 2 (n + 1) * B 2 (n + 2)) ≤
          n * (n + 1) * (n + 2) := by
        convert hbound using 1; ring
      omega
  · rintro ⟨ha', hb', hc'⟩
    rw [ha', hb', hc']
    have hpair' : n * n < (n + 1) * (n + 2) := by nlinarith
    convert Nat.mul_lt_mul_of_pos_left hpair' hn0 using 1 <;> ring

theorem prod_B_two_Ico_three (n : ℕ) :
    (∏ m ∈ Finset.Ico n (n + 3), B 2 m) = B 2 n * B 2 (n + 1) * B 2 (n + 2) := by
  rw [show n + 3 = (n + 2) + 1 from rfl, Finset.prod_Ico_succ_top (by omega),
    show n + 2 = (n + 1) + 1 from rfl, Finset.prod_Ico_succ_top (by omega)]
  simp

/-- The eventual cube bound for three terms is equivalent to eventual absence of
consecutive powerful triples. -/
theorem eventually_prod_B_two_Ico_three_le_cube_iff :
    (∀ᶠ n : ℕ in atTop, (∏ m ∈ Finset.Ico n (n + 3), B 2 m) ≤ n ^ 3) ↔
      ∀ᶠ n : ℕ in atTop, ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)) := by
  apply eventually_congr
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  rw [prod_B_two_Ico_three, ← not_lt, triple_gt_cube_iff_powerful hn]

/-- The `(k, r) = (3, 1)` case of the power bound holds exactly when there are
finitely many starting points of consecutive powerful triples. -/
theorem h2_three_one_iff_finite_powerful_triples :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∏ m ∈ Finset.Ico n (n + 3), B 2 m) ^ (1 : ℕ) ≤ n ^ (2 * 1 + 1)) ↔
      {n : ℕ | Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)}.Finite := by
  simp only [pow_one, show (2 * 1 + 1 : ℕ) = 3 from rfl, ← eventually_atTop]
  rw [eventually_prod_B_two_Ico_three_le_cube_iff, ← Nat.cofinite_eq_atTop,
    eventually_cofinite]
  simp

#print axioms h2_three_one_iff_finite_powerful_triples
#print axioms B_two_eq_iff_powerful
#print axioms triple_gt_cube_iff_powerful
#print axioms eventually_prod_B_two_Ico_three_le_cube_iff

end Erdos367
