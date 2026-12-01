import TateGenerate
import TateLift
import TateFreeCard
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # The finite free 2-adic Tate module and its finite evaluation images -/

namespace TateStructure

variable (A : Type*) [AddCommGroup A]

/-- Rank of the compatible 2-power division towers as a 2-adic module. -/
noncomputable def rank := Module.finrank ℤ_[2] (TateEval.towers A)

variable [Finite {z : A // (2 : ℕ) • z = 0}]

instance modTwoFinite : Finite (TateEval.towers A ⧸
    (nsmulAddMonoidHom (α := TateEval.towers A) 2).range) := by
  have : Finite (TateEval.eval A 1).range :=
    Finite.of_injective (fun z : (TateEval.eval A 1).range =>
      (⟨z.1, by simpa only [pow_one] using ((TateLift.mem_range_eval_iff A 1 z.1).mp z.2).1⟩ :
        {x : A // (2 : ℕ) • x = 0})) (fun u v h => Subtype.ext (congrArg (fun p : {x : A // (2 : ℕ) • x = 0} => p.val) h))
  simpa only [pow_one] using Finite.of_equiv _ (TateEval.quotientEquiv A 1).symm.toEquiv

instance finiteModule : Module.Finite ℤ_[2] (TateEval.towers A) := TateGenerate.module_finite A

noncomputable instance freeModule : Module.Free ℤ_[2] (TateEval.towers A) :=
  (Module.free_iff_isTorsionFree).2 inferInstance

/-- At level n the liftable subgroup is a product of cyclic groups of order 2^n. -/
noncomputable def liftableEquiv (n : ℕ) :
    (TateEval.eval A n).range ≃+ (Fin (rank A) → ZMod (2^n)) :=
  (TateEval.quotientEquiv A n).symm.trans (TateFreeCard.quotientEquiv (TateEval.towers A) n)

theorem card_liftable (n : ℕ) : Nat.card (TateEval.eval A n).range = (2^n)^rank A := by
  rw [Nat.card_congr (liftableEquiv A n).toEquiv, Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

theorem log_stable : Nat.log 2 (Nat.card {x : A // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x}) = rank A := by
  let e : {x : A // (2 : ℕ) • x = 0 ∧ ∀ j : ℕ, ∃ y : A, (2 ^ j : ℕ) • y = x} ≃
      (TateEval.eval A 1).range :=
    ⟨fun x => ⟨x.val, (TateLift.mem_range_eval_iff A 1 x.val).2 (by simpa using x.property)⟩,
     fun x => ⟨x.val, by simpa using (TateLift.mem_range_eval_iff A 1 x.val).1 x.property⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, card_liftable, pow_one, Nat.log_pow (by decide : 1 < 2)]

end TateStructure
#print axioms TateStructure.freeModule
#print axioms TateStructure.log_stable
#print axioms TateStructure.liftableEquiv
