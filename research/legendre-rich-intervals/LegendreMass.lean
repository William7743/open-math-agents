import Mathlib

open scoped BigOperators Nat.Prime
open Filter

namespace LegendreMass

/-- The number of primes strictly between consecutive squares. -/
def occ (n : ℕ) : ℕ :=
  ((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card

private theorem square_not_prime (n : ℕ) : ¬ Nat.Prime (n ^ 2) := by
  rw [pow_two, Nat.prime_mul_iff]
  rintro (⟨hp, hn⟩ | ⟨hp, hn⟩) <;> exact hp.ne_one hn

private theorem primeCounting_step (n : ℕ) :
    π ((n + 1) ^ 2) = π (n ^ 2) + occ n := by
  let s := (n ^ 2).primesLE
  let t := (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime
  have hdis : Disjoint s t := by
    refine Finset.disjoint_left.mpr fun p hs ht => ?_
    exact (not_lt_of_ge (Nat.mem_primesLE.mp hs).1)
      (Finset.mem_Ioo.mp (Finset.mem_filter.mp ht).1).1
  have hunion : (((n + 1) ^ 2).primesLE) = s ∪ t := by
    ext p
    simp only [s, t, Nat.mem_primesLE, Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
    have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) _
    constructor
    · rintro ⟨hp, hprime⟩
      have hpne : p ≠ (n + 1) ^ 2 := fun h => square_not_prime _ (h ▸ hprime)
      by_cases hb : p ≤ n ^ 2
      · exact Or.inl ⟨hb, hprime⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hprime⟩
    · rintro (⟨hp, hprime⟩ | ⟨⟨_, hp⟩, hprime⟩)
      · exact ⟨hp.trans hsq, hprime⟩
      · exact ⟨hp.le, hprime⟩
  rw [← Nat.primesLE_card_eq_primeCounting, hunion, Finset.card_union_of_disjoint hdis]
  simp [s, t, occ]

/-- The square-block counts telescope to the prime-counting increment. -/
theorem sum_block {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (occ k : ℝ) = (π (b ^ 2) : ℝ) - π (a ^ 2) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    push_cast [primeCounting_step]
    ring

/-- Chebyshev's bounds give positive mass across the square blocks from `N` to `4N`. -/
theorem large_block_primes_explicit :
    ∀ᶠ N : ℕ in atTop, (Real.log 2 / 2) * (N : ℝ) ^ 2 / Real.log N ≤
      ∑ k ∈ Finset.Ico N (4 * N), (occ k : ℝ) := by
  have hL : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLpos : 0 < Real.log 2 := by linarith
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop := by
    exact (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    ht.eventually (Chebyshev.eventually_primeCounting_le hLpos)] with N hN hupper
  let x : ℝ := N
  let y : ℝ := (4 * x) ^ 2
  have hx : 4 ≤ x := by
    change (4 : ℝ) ≤ (N : ℝ)
    exact_mod_cast hN
  have hxpos : 0 < x := by linarith
  have hy : 2 ≤ y := by dsimp [y]; nlinarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogx_sq : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [Real.log_pow]
    norm_num
  have hlogy_le : Real.log y ≤ 4 * Real.log x := by
    have hf : Real.log 4 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    calc
      Real.log y = 2 * (Real.log 4 + Real.log x) := by
        dsimp [y]
        rw [Real.log_pow, Real.log_mul (by norm_num) hxpos.ne']
        norm_num
      _ ≤ _ := by linarith
  have hlogerr : Real.log (y + 1) ≤ 8 * Real.log 2 * x ^ 2 := by
    calc
      Real.log (y + 1) ≤ Real.log (y ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith [sq_nonneg (y - 2)])
      _ = 2 * Real.log y := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * Real.log x := by linarith
      _ ≤ 8 * x := by linarith [Real.log_le_sub_one_of_pos hxpos]
      _ ≤ 8 * Real.log 2 * x ^ 2 := by
        have hxx : 8 * x ≤ 4 * x ^ 2 := by nlinarith [sq_nonneg (x - 4)]
        calc
          8 * x ≤ 4 * x ^ 2 := hxx
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
  have hlower : 2 * Real.log 2 * x ^ 2 / Real.log x ≤ (π ((4 * N) ^ 2) : ℝ) := by
    have hpi := Chebyshev.pi_ge ((4 * N) ^ 2)
    push_cast at hpi
    change (y * Real.log 2 - Real.log (y + 1)) / Real.log y ≤ _ at hpi
    apply le_trans _ hpi
    apply (div_le_div_iff₀ hlogx hlogy).mpr
    have hnum : 8 * Real.log 2 * x ^ 2 ≤ y * Real.log 2 - Real.log (y + 1) := by
      have hyid : y * Real.log 2 = 16 * Real.log 2 * x ^ 2 := by dsimp [y]; ring
      linarith
    calc
      (2 * Real.log 2 * x ^ 2) * Real.log y ≤
          (2 * Real.log 2 * x ^ 2) * (4 * Real.log x) :=
        mul_le_mul_of_nonneg_left hlogy_le (by positivity)
      _ = (8 * Real.log 2 * x ^ 2) * Real.log x := by ring
      _ ≤ (y * Real.log 2 - Real.log (y + 1)) * Real.log x :=
        mul_le_mul_of_nonneg_right hnum hlogx.le
  have hupper' : (π (N ^ 2) : ℝ) ≤ (3 / 2) * Real.log 2 * x ^ 2 / Real.log x := by
    change (π ⌊x ^ 2⌋₊ : ℝ) ≤ (Real.log 4 + Real.log 2) * x ^ 2 /
      Real.log (x ^ 2) at hupper
    have hfloor : ⌊x ^ 2⌋₊ = N ^ 2 := by
      dsimp [x]
      exact_mod_cast Nat.floor_natCast (N ^ 2)
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hfloor, hlog4, hlogx_sq] at hupper
    convert hupper using 1
    field_simp
    ring
  rw [sum_block (by omega : N ≤ 4 * N)]
  change Real.log 2 / 2 * x ^ 2 / Real.log x ≤ _
  have heq : Real.log 2 / 2 * x ^ 2 / Real.log x =
      2 * Real.log 2 * x ^ 2 / Real.log x -
        (3 / 2) * Real.log 2 * x ^ 2 / Real.log x := by ring
  rw [heq]
  exact sub_le_sub hlower hupper'

/-- The square-block mass bound with an existential constant. -/
theorem large_block_primes :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * (N : ℝ) ^ 2 / Real.log N ≤ ∑ k ∈ Finset.Ico N (4 * N), (occ k : ℝ) :=
  ⟨Real.log 2 / 2, by positivity, large_block_primes_explicit⟩

#print axioms large_block_primes_explicit
#print axioms large_block_primes

end LegendreMass
