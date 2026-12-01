import TateDefect
import TateStructure
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2

/-! # Eventual stabilization of the torsion-layer defects -/

namespace TateStabilize

open TateDefect

/-- Eventually the defect maps are bijections and the torsion-layer cardinality
is the product of the stabilized defect cardinality and the tower-image cardinality. -/
theorem eventually_step_bijective_and_card (A : Type*) [AddCommGroup A]
    [Finite {z : A // (2 : ℕ) • z = 0}] :
    ∃ N : ℕ, ∀ n ≥ N, Function.Bijective (step A n) ∧
      Nat.card (K A n) = Nat.card (defect A N) * (2 ^ n) ^ TateStructure.rank A := by
  let V := {x : A // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x}
  have hrank : Nat.log 2 (Nat.card V) = TateStructure.rank A := TateStructure.log_stable A
  obtain ⟨N, hN⟩ :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.eventual_growth (A := A) inferInstance
  have hcard (n : ℕ) :
      Nat.card (K A n) = Nat.card (defect A n) * (2 ^ n) ^ TateStructure.rank A := by
    rw [TateDefect.card_K]
    exact congrArg (Nat.card (defect A n) * ·) (TateStructure.card_liftable A n)
  have hstep (n : ℕ) (hn : N ≤ n) : Nat.card (defect A n) = Nat.card (defect A (n + 1)) := by
    have h := (hN n hn).2
    change Nat.card (K A (n + 1)) = 2 ^ Nat.log 2 (Nat.card V) * Nat.card (K A n) at h
    rw [hrank, hcard (n + 1), hcard n, pow_succ' 2 n, mul_pow] at h
    have hpos : 0 < 2 ^ TateStructure.rank A * (2 ^ n) ^ TateStructure.rank A := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc
      Nat.card (defect A n) * (2 ^ TateStructure.rank A * (2 ^ n) ^ TateStructure.rank A) =
          2 ^ TateStructure.rank A * (Nat.card (defect A n) * (2 ^ n) ^ TateStructure.rank A) := by
        ac_rfl
      _ = Nat.card (defect A (n + 1)) * (2 ^ TateStructure.rank A * (2 ^ n) ^ TateStructure.rank A) :=
        h.symm
  have hconstant (n : ℕ) (hn : N ≤ n) : Nat.card (defect A n) = Nat.card (defect A N) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hstep n hn).symm.trans ih
  refine ⟨N, fun n hn => ⟨step_bijective_of_card_eq A n (hstep n hn), ?_⟩⟩
  rw [hcard, hconstant n hn]

end TateStabilize

#print axioms TateStabilize.eventually_step_bijective_and_card
