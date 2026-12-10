import Goldbach

namespace PrimeGap
open OMA.S_oeis_a068192

/-- A prime complement at offset d, with a small prime divisor for each earlier complement. -/
def certStep (F d : ℕ) : Prop :=
  2 ≤ d ∧ d < F ∧ (F - d).Prime ∧
    ∀ e, 2 ≤ e → e < d → ∃ q, q.Prime ∧ q ^ 2 ≤ F - e ∧ q ∣ F - e

theorem certStep_iff {F d : ℕ} (hF : 5 ≤ F) : certStep F d ↔ d = offset F := by
  obtain ⟨hoff, hoffF, hcomp, hmin⟩ := offset_spec hF
  constructor
  · rintro ⟨hd, hdF, hprime, hwitness⟩
    apply le_antisymm _ (hmin d hd hdF hprime)
    by_contra! hlt
    obtain ⟨q, hq, hsq, hdvd⟩ := hwitness (offset F) hoff hlt
    have heq := (Nat.prime_dvd_prime_iff_eq hq hcomp).mp hdvd
    have hltSq : q < q ^ 2 := by
      have hqtwo := hq.two_le
      nlinarith
    omega
  · rintro rfl
    refine ⟨hoff, hoffF, hcomp, fun e he heoff => ?_⟩
    have heF : e < F := by omega
    have hn : ¬(F - e).Prime := fun hp => (not_le_of_gt heoff) (hmin e he heF hp)
    exact ⟨(F - e).minFac, Nat.minFac_prime (by omega),
      Nat.minFac_sq_le_self (by omega) hn, Nat.minFac_dvd _⟩

/-- The checks needed to identify the sequence through index n, inclusive. -/
def certPrefix (x : ℕ → ℕ) (n : ℕ) : Prop :=
  x 0 = 2 ∧ ∀ i, i + 1 ≤ n → certStep (center x (i + 1)) (x (i + 1))

private theorem center_eq_of_prefix {x y : ℕ → ℕ} {n : ℕ}
    (h : ∀ j < n, x j = y j) : center x n = center y n := by
  unfold center
  congr 1
  exact Finset.prod_congr rfl (fun j _ => h j.val j.isLt)

theorem certPrefix_iff {x : ℕ → ℕ} {n : ℕ} : certPrefix x n ↔ ∀ i ≤ n, x i = aSeq i := by
  constructor
  · intro h i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      cases i with
      | zero => simpa only [aSeq] using h.1
      | succ i =>
        have hc : center x (i + 1) = center aSeq (i + 1) :=
          center_eq_of_prefix (fun j hj => ih j hj (by omega))
        have hF := center_ge_eight (n := i + 1) (by omega)
        have hs := h.2 i hi
        rw [hc] at hs
        exact ((certStep_iff (by omega)).mp hs).trans (term_succ i).symm
  · intro h
    refine ⟨by simpa only [aSeq] using h 0 (Nat.zero_le n), fun i hi => ?_⟩
    have hc : center x (i + 1) = center aSeq (i + 1) :=
      center_eq_of_prefix (fun j hj => h j (by omega))
    have hF := center_ge_eight (n := i + 1) (by omega)
    rw [hc, h (i + 1) hi, term_succ i]
    exact (certStep_iff (by omega)).mpr rfl

end PrimeGap

#print axioms PrimeGap.certStep_iff
#print axioms PrimeGap.certPrefix_iff
