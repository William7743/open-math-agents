import TateEval
import Mathlib

namespace TateScalar

open TateEval

variable {A : Type*} [AddCommGroup A]

private def torsionAt (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) (2 ^ n)).ker

local instance (n : ℕ) : Module (ZMod (2 ^ n)) (torsionAt A n) :=
  AddCommGroup.zmodModule fun x => Subtype.ext x.property

private def coordinate (t : towers A) (n : ℕ) : torsionAt A n :=
  ⟨(t : ℕ → A) n, by
    change (2 ^ n : ℕ) • (t : ℕ → A) n = 0
    simpa using (eval_smul_shift t 0 n).trans t.property.1⟩

private theorem residue_smul_val {n : ℕ} (r : ZMod (2 ^ n)) (x : torsionAt A n) :
    ((r • x : torsionAt A n) : A) = r.val • (x : A) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul]
  rfl

private theorem residue_compat (a : ℤ_[2]) (n : ℕ) :
    ((PadicInt.toZModPow (n + 1) a).val : ZMod (2 ^ n)) = PadicInt.toZModPow n a := by
  calc
    _ = ZMod.cast ((↑(PadicInt.toZModPow (n + 1) a).val : ZMod (2 ^ (n + 1)))) :=
      (ZMod.cast_natCast (pow_dvd_pow 2 (Nat.le_succ n)) _).symm
    _ = _ := by rw [ZMod.natCast_zmod_val, PadicInt.cast_toZModPow n (n + 1) (Nat.le_succ n)]

private noncomputable def scale (a : ℤ_[2]) (t : towers A) : towers A :=
  ⟨fun n => ((PadicInt.toZModPow n a • coordinate t n : torsionAt A n) : A), by
    refine ⟨?_, fun n => ?_⟩
    · change ((PadicInt.toZModPow 0 a • coordinate t 0 : torsionAt A 0) : A) = 0
      rw [residue_smul_val]
      change (PadicInt.toZModPow 0 a).val • (t : ℕ → A) 0 = 0
      rw [t.property.1, nsmul_zero]
    · change (2 : ℕ) • ((PadicInt.toZModPow (n + 1) a • coordinate t (n + 1) :
        torsionAt A (n + 1)) : A) =
          ((PadicInt.toZModPow n a • coordinate t n : torsionAt A n) : A)
      rw [residue_smul_val (PadicInt.toZModPow (n + 1) a)]
      change (2 : ℕ) • ((PadicInt.toZModPow (n + 1) a).val • (t : ℕ → A) (n + 1)) = _
      rw [← mul_nsmul, Nat.mul_comm _ 2, mul_nsmul, t.property.2 n, ← residue_compat a n,
        Nat.cast_smul_eq_nsmul]
      rfl⟩

private theorem coordinate_scale (a : ℤ_[2]) (t : towers A) (n : ℕ) :
    coordinate (scale a t) n = PadicInt.toZModPow n a • coordinate t n := rfl

noncomputable instance instModule : Module ℤ_[2] (towers A) where
  smul := scale
  one_smul t := by
    apply Subtype.ext (funext fun n => ?_)
    exact congrArg Subtype.val (show coordinate (scale 1 t) n = coordinate t n by
      rw [coordinate_scale, map_one, one_smul])
  mul_smul a b t := by
    apply Subtype.ext (funext fun n => ?_)
    exact congrArg Subtype.val (show coordinate (scale (a * b) t) n =
      coordinate (scale a (scale b t)) n by
        simp only [coordinate_scale, map_mul, mul_smul])
  smul_zero a := by
    apply Subtype.ext (funext fun n => ?_)
    exact congrArg Subtype.val (show coordinate (scale a (0 : towers A)) n = 0 by
      rw [coordinate_scale, show coordinate (0 : towers A) n = 0 from rfl, smul_zero])
  smul_add a s t := by
    apply Subtype.ext (funext fun n => ?_)
    exact congrArg Subtype.val (show coordinate (scale a (s + t)) n =
      coordinate (scale a s) n + coordinate (scale a t) n by
        rw [coordinate_scale, coordinate_scale, coordinate_scale,
          show coordinate (s + t) n = coordinate s n + coordinate t n from rfl, smul_add])
  add_smul a b t := by
    apply Subtype.ext (funext fun n => ?_)
    exact congrArg Subtype.val (show coordinate (scale (a + b) t) n =
      coordinate (scale a t) n + coordinate (scale b t) n by
        simp only [coordinate_scale, map_add, add_smul])
  zero_smul t := by
    apply Subtype.ext (funext fun n => ?_)
    exact congrArg Subtype.val (show coordinate (scale 0 t) n = 0 by
      rw [coordinate_scale, map_zero, zero_smul])

/-- The action on coordinate `n` uses the natural representative of the scalar modulo `2 ^ n`. -/
theorem smul_coord (a : ℤ_[2]) (t : towers A) (n : ℕ) :
    ((a • t : towers A) : ℕ → A) n = (PadicInt.toZModPow n a).val • (t : ℕ → A) n :=
  residue_smul_val _ _

/-- An integer representative of a scalar modulo `2 ^ n` acts the same way on coordinate `n`. -/
theorem smul_coord_of_int (a : ℤ_[2]) (t : towers A) (n : ℕ) (z : ℤ)
    (h : PadicInt.toZModPow n a = (z : ZMod (2 ^ n))) :
    ((a • t : towers A) : ℕ → A) n = z • (t : ℕ → A) n := by
  change ((PadicInt.toZModPow n a • coordinate t n : torsionAt A n) : A) = _
  rw [h, Int.cast_smul_eq_zsmul]
  rfl

private theorem pow_two_smul_injective (n : ℕ) :
    Function.Injective fun t : towers A => (2 : ℤ_[2]) ^ n • t := by
  induction n with
  | zero =>
    simp only [pow_zero, one_smul]
    exact fun _ _ h => h
  | succ n ih =>
    intro s t h
    simp only [pow_succ, mul_smul] at h
    have hc := ih h
    apply two_nsmul_injective A
    change (2 : ℕ) • s = (2 : ℕ) • t
    change (↑(2 : ℕ) : ℤ_[2]) • s = (↑(2 : ℕ) : ℤ_[2]) • t at hc
    simpa only [Nat.cast_smul_eq_nsmul] using hc

instance instIsTorsionFree : Module.IsTorsionFree ℤ_[2] (towers A) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro a t h
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    rw [PadicInt.unitCoeff_spec ha, mul_smul] at h
    have hpow : (2 : ℤ_[2]) ^ a.valuation • t = 0 :=
      (PadicInt.unitCoeff ha).isUnit.smul_left_cancel.mp (by rwa [smul_zero])
    apply pow_two_smul_injective a.valuation
    change (2 : ℤ_[2]) ^ a.valuation • t = (2 : ℤ_[2]) ^ a.valuation • (0 : towers A)
    rwa [smul_zero]

end TateScalar

#print axioms TateScalar.instModule
#print axioms TateScalar.smul_coord
#print axioms TateScalar.smul_coord_of_int
#print axioms TateScalar.instIsTorsionFree
