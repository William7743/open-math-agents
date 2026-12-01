import Mathlib

/-! Finite quotients of a finite free 2-adic module, using reduction of coordinates. -/
namespace TateFreeCard

variable (M : Type*) [AddCommGroup M] [Module ℤ_[2] M] [Module.Finite ℤ_[2] M]
  [Module.Free ℤ_[2] M]

noncomputable def coordinates (n : ℕ) : M →+ (Fin (Module.finrank ℤ_[2] M) → ZMod (2^n)) where
  toFun x i := PadicInt.toZModPow n ((Module.finBasis ℤ_[2] M).equivFun x i)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem coordinates_surjective (n : ℕ) : Function.Surjective (coordinates M n) := by
  classical
  intro x
  choose f hf using fun i => ZMod.intCast_surjective (x i)
  let B := (Module.finBasis ℤ_[2] M).equivFun
  refine ⟨B.symm (fun i => (f i : ℤ_[2])),?_⟩
  funext i
  change PadicInt.toZModPow n (B (B.symm _) i) = _
  rw [B.apply_symm_apply, map_intCast]
  exact hf i

theorem ker_coordinates (n : ℕ) :
    (coordinates M n).ker = (nsmulAddMonoidHom (α:=M) (2^n)).range := by
  classical
  let B := (Module.finBasis ℤ_[2] M).equivFun
  ext x
  constructor
  · intro hx
    have h (i) : (2:ℤ_[2])^n ∣ B x i := by
      apply Ideal.mem_span_singleton.mp
      have hm : B x i ∈ RingHom.ker (PadicInt.toZModPow (p:=2) n) :=
        RingHom.mem_ker.mpr (congrFun (AddMonoidHom.mem_ker.mp hx) i)
      simpa only [PadicInt.ker_toZModPow, Nat.cast_ofNat] using hm
    choose y hy using h
    refine ⟨B.symm y,B.injective ?_⟩
    change B ((2^n:ℕ) • B.symm y) = B x
    rw [map_nsmul,B.apply_symm_apply]
    funext i
    simpa only [Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using (hy i).symm
  · rintro ⟨y,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    change coordinates M n ((2^n:ℕ) • y) = 0
    rw [map_nsmul]
    funext i
    simp [nsmul_eq_mul]

noncomputable def quotientEquiv (n : ℕ) :
    (M ⧸ (nsmulAddMonoidHom (α:=M) (2^n)).range) ≃+
      (Fin (Module.finrank ℤ_[2] M) → ZMod (2^n)) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_coordinates M n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (coordinates_surjective M n))

theorem quotient_card (n : ℕ) :
    Nat.card (M ⧸ (nsmulAddMonoidHom (α:=M) (2^n)).range) = (2^n)^Module.finrank ℤ_[2] M := by
  rw [Nat.card_congr (quotientEquiv M n).toEquiv, Nat.card_fun]
  simp [Nat.card_eq_fintype_card]

end TateFreeCard
#print axioms TateFreeCard.quotient_card