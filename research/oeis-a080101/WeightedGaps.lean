import TripleCriterion
import ReciprocalPowers

namespace OeisA80101

theorem summable_weighted_primePowGaps :
    Summable (fun i : ℕ => ((primePowGap i).card : ℝ) /
      (Nat.nth Nat.Prime (i + 1) : ℝ)) := by
  classical
  let Entry := Σ i : ℕ, {x : ℕ // x ∈ primePowGap i}
  have bounds (a : Entry) :
      Nat.nth Nat.Prime a.1 < a.2.val ∧ a.2.val < Nat.nth Nat.Prime (a.1 + 1) :=
    Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2.prop).1
  let toPower (a : Entry) : {x : ℕ // IsPrimePow x ∧ ¬ x.Prime} :=
    ⟨a.2.val, (Finset.mem_filter.mp a.2.prop).2,
      fun hp => (bounds a).1.not_ge (Nat.le_nth_of_lt_nth_succ (bounds a).2 hp)⟩
  have hmono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have ordered (a b : Entry) (hx : a.2.val = b.2.val) : a.1 ≤ b.1 := by
    by_contra! h
    have hle := hmono.monotone (Nat.succ_le_of_lt h)
    exact (bounds b).2.not_ge (hle.trans ((bounds a).1.le.trans_eq hx))
  have hinj : Function.Injective toPower := by
    rintro ⟨i, x⟩ ⟨j, y⟩ h
    have hval : x.val = y.val := congrArg Subtype.val h
    have hij : i = j := le_antisymm (ordered ⟨i,x⟩ ⟨j,y⟩ hval)
      (ordered ⟨j,y⟩ ⟨i,x⟩ hval.symm)
    subst j
    obtain rfl : x = y := Subtype.ext hval
    rfl
  let w (a : Entry) : ℝ := 1 / (Nat.nth Nat.Prime (a.1 + 1) : ℝ)
  have hnonneg (a : Entry) : 0 ≤ w a := by
    dsimp [w]
    positivity
  have hs : Summable w := by
    refine (summable_reciprocal_compositePrimePowers.comp_injective hinj).of_nonneg_of_le
      hnonneg (fun a => ?_)
    have hpos : 0 < a.2.val := Nat.zero_lt_of_lt (bounds a).1
    exact one_div_le_one_div_of_le (by exact_mod_cast hpos)
      (by exact_mod_cast (bounds a).2.le)
  have hgrouped := ((summable_sigma_of_nonneg hnonneg).mp hs).2
  refine hgrouped.congr fun i => ?_
  simp [w, tsum_fintype, nsmul_eq_mul, div_eq_mul_inv]

end OeisA80101

#print axioms OeisA80101.summable_weighted_primePowGaps
