import TateEval
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1

/-!
# Image of coordinate evaluation on compatible division towers
-/

namespace TateLift

/-- The image at level `n` consists of the elements killed by `2^n` that admit
division by every power of two. -/
theorem mem_range_eval_iff (A : Type*) [AddCommGroup A]
    [hfin : Finite {z : A // (2 : ℕ) • z = 0}] (n : ℕ) (x : A) :
    x ∈ (TateEval.eval A n).range ↔
      (2 ^ n : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x := by
  constructor
  · rintro ⟨t, rfl⟩
    change (2 ^ n : ℕ) • t.val n = 0 ∧
      ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = t.val n
    exact ⟨(by simpa using (TateEval.eval_smul_shift t 0 n).trans t.property.1),
      fun j ↦ ⟨t.val (n + j), TateEval.eval_smul_shift t n j⟩⟩
  · rintro ⟨hx, hdiv⟩
    have hK : {z : A | (2 : ℕ) • z = 0}.Finite := Set.finite_coe_iff.mp hfin
    let D := {z : A // ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = z}
    choose half hhalf using
      fun z : D ↦ OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.exists_divisible_half hK z.2
    let u : ℕ → D :=
      fun j ↦ Nat.rec ⟨x, hdiv⟩ (fun _ z ↦ ⟨half z, (hhalf z).1⟩) j
    have hu (j : ℕ) : (2 : ℕ) • (u (j + 1)).1 = (u j).1 := (hhalf (u j)).2
    let t (k : ℕ) : A := if k < n then (2 ^ (n - k) : ℕ) • x else (u (k - n)).1
    have hbefore (k : ℕ) (hk : k ≤ n) : t k = (2 ^ (n - k) : ℕ) • x := by
      rcases lt_or_eq_of_le hk with h | rfl
      · exact if_pos h
      · simp [t, u]
    have hafter (k : ℕ) (hk : n ≤ k) : t k = (u (k - n)).1 :=
      if_neg (not_lt_of_ge hk)
    have ht0 : t 0 = 0 := by
      rw [hbefore 0 (Nat.zero_le n), Nat.sub_zero, hx]
    have ht (k : ℕ) : (2 : ℕ) • t (k + 1) = t k := by
      by_cases hk : k < n
      · have hdiff : n - k = (n - (k + 1)) + 1 := by omega
        rw [hbefore (k + 1) (Nat.succ_le_of_lt hk), hbefore k hk.le,
          ← mul_smul, ← pow_succ', ← hdiff]
      · have hn : n ≤ k := Nat.le_of_not_gt hk
        have hdiff : k + 1 - n = (k - n) + 1 := by omega
        rw [hafter (k + 1) (by omega), hafter k hn, hdiff, hu]
    refine ⟨⟨t, ht0, ht⟩, ?_⟩
    change t n = x
    rw [hbefore n le_rfl, Nat.sub_self, pow_zero, one_nsmul]

end TateLift

#print axioms TateLift.mem_range_eval_iff
