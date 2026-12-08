import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.NormNum

namespace OeisA80101

theorem summable_reciprocal_powers :
    Summable (fun bk : ℕ × ℕ => 1 / ((bk.1 : ℝ) + 2) ^ (bk.2 + 2)) := by
  have hsq : Summable (fun b : ℕ => 1 / ((b : ℝ) + 2) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using
      (summable_nat_add_iff 2).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_norm_lt_one (by norm_num)
  have hprod := hsq.mul_of_nonneg hgeo (fun b => by positivity) (fun k => by positivity)
  refine hprod.of_nonneg_of_le (fun bk => by positivity) ?_
  rintro ⟨b, k⟩
  dsimp only
  have hb : (2 : ℝ) ≤ (b : ℝ) + 2 := le_add_of_nonneg_left (Nat.cast_nonneg b)
  have hinv : (1 : ℝ) / ((b : ℝ) + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hb
  calc
    1 / ((b : ℝ) + 2) ^ (k + 2) =
        (1 / ((b : ℝ) + 2) ^ 2) * (1 / ((b : ℝ) + 2)) ^ k := by
          rw [pow_add, one_div_pow, one_div_mul_one_div, mul_comm]
    _ ≤ (1 / ((b : ℝ) + 2) ^ 2) * (1 / 2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv _) (by positivity)

theorem summable_reciprocal_compositePrimePowers :
    Summable (fun n : {x : ℕ // IsPrimePow x ∧ ¬ x.Prime} => 1 / (n.val : ℝ)) := by
  classical
  let C := {x : ℕ // IsPrimePow x ∧ ¬ x.Prime}
  have repr (n : C) : ∃ bk : ℕ × ℕ, (bk.1 + 2) ^ (bk.2 + 2) = n.val := by
    obtain ⟨p, k, hp, hk, hpow⟩ := (isPrimePow_nat_iff n.val).mp n.prop.1
    have hk₂ : 2 ≤ k := by
      by_contra! h
      have hk₁ : k = 1 := by omega
      apply n.prop.2
      simpa [hk₁, ← hpow] using hp
    exact ⟨⟨p - 2, k - 2⟩, by
      simpa only [Nat.sub_add_cancel hp.two_le, Nat.sub_add_cancel hk₂] using hpow⟩
  let f (n : C) : ℕ × ℕ := Classical.choose (repr n)
  have hf (n : C) : ((f n).1 + 2) ^ ((f n).2 + 2) = n.val :=
    Classical.choose_spec (repr n)
  have hinj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext ((hf a).symm.trans ((congrArg
      (fun bk : ℕ × ℕ => (bk.1 + 2) ^ (bk.2 + 2)) hab).trans (hf b)))
  refine (summable_reciprocal_powers.comp_injective hinj).congr fun n => ?_
  change 1 / (((f n).1 : ℝ) + 2) ^ ((f n).2 + 2) = 1 / (n.val : ℝ)
  exact congrArg (fun x : ℝ => 1 / x) (by exact_mod_cast hf n)

end OeisA80101

#print axioms OeisA80101.summable_reciprocal_compositePrimePowers
