import TateLift

/-!
# Quotients of torsion layers by the image of tower evaluation
-/

namespace TateDefect

/-- The subgroup killed by multiplication by `2^n`. -/
def K (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) (2 ^ n)).ker

/-- The image of evaluation at level `n`. -/
def I (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (TateEval.eval A n).range

theorem image_le_layer (A : Type*) [AddCommGroup A] (n : ℕ) : I A n ≤ K A n := by
  rintro _ ⟨t, rfl⟩
  change (2 ^ n : ℕ) • t.val n = 0
  simpa using (TateEval.eval_smul_shift t 0 n).trans t.property.1

/-- The image of evaluation as a subgroup of the torsion layer. -/
def imageInLayer (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup (K A n) :=
  (I A n).addSubgroupOf (K A n)

/-- The quotient of the torsion layer by the image of tower evaluation. -/
abbrev defect (A : Type*) [AddCommGroup A] (n : ℕ) :=
  K A n ⧸ imageInLayer A n

theorem layer_le (A : Type*) [AddCommGroup A] (n : ℕ) : K A n ≤ K A (n + 1) := by
  intro x hx
  change (2 ^ n : ℕ) • x = 0 at hx
  change (2 ^ (n + 1) : ℕ) • x = 0
  rw [pow_succ', mul_smul, hx, nsmul_zero]

/-- Inclusion of one torsion layer into the next. -/
def layerInclusion (A : Type*) [AddCommGroup A] (n : ℕ) : K A n →+ K A (n + 1) :=
  AddSubgroup.inclusion (layer_le A n)

theorem comap_layerInclusion_imageInLayer (A : Type*) [AddCommGroup A]
    [Finite {z : A // (2 : ℕ) • z = 0}] (n : ℕ) :
    (imageInLayer A (n + 1)).comap (layerInclusion A n) = imageInLayer A n := by
  ext x
  change (x : A) ∈ (TateEval.eval A (n + 1)).range ↔ (x : A) ∈ (TateEval.eval A n).range
  have hx : (2 ^ n : ℕ) • (x : A) = 0 := x.property
  have hx' : (2 ^ (n + 1) : ℕ) • (x : A) = 0 := layer_le A n x.property
  rw [TateLift.mem_range_eval_iff, TateLift.mem_range_eval_iff, hx, hx']

/-- The map on the quotients induced by the inclusion of adjacent torsion layers. -/
def step (A : Type*) [AddCommGroup A]
    [Finite {z : A // (2 : ℕ) • z = 0}] (n : ℕ) : defect A n →+ defect A (n + 1) :=
  QuotientAddGroup.map (imageInLayer A n) (imageInLayer A (n + 1)) (layerInclusion A n)
    (comap_layerInclusion_imageInLayer A n).ge

theorem step_injective (A : Type*) [AddCommGroup A]
    [Finite {z : A // (2 : ℕ) • z = 0}] (n : ℕ) : Function.Injective (step A n) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, step, QuotientAddGroup.ker_map,
    comap_layerInclusion_imageInLayer, QuotientAddGroup.map_mk'_self]

instance finiteK (A : Type*) [AddCommGroup A] [hfin : Finite {z : A // (2 : ℕ) • z = 0}]
    (n : ℕ) : Finite (K A n) := by
  have hK : {z : A | (2 : ℕ) • z = 0}.Finite := Set.finite_coe_iff.mp hfin
  exact Set.finite_coe_iff.mpr
    (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.layer_finite hK n)

instance finiteI (A : Type*) [AddCommGroup A] [Finite {z : A // (2 : ℕ) • z = 0}]
    (n : ℕ) : Finite (I A n) :=
  Finite.of_injective (AddSubgroup.inclusion (image_le_layer A n)) fun _ _ h ↦
    Subtype.ext (congrArg (fun z : K A n ↦ (z : A)) h)

instance finiteDefect (A : Type*) [AddCommGroup A] [Finite {z : A // (2 : ℕ) • z = 0}]
    (n : ℕ) : Finite (defect A n) :=
  Finite.of_surjective (QuotientAddGroup.mk' (imageInLayer A n))
    (QuotientAddGroup.mk'_surjective (imageInLayer A n))

theorem step_bijective_of_card_eq (A : Type*) [AddCommGroup A]
    [Finite {z : A // (2 : ℕ) • z = 0}] (n : ℕ)
    (h : Nat.card (defect A n) = Nat.card (defect A (n + 1))) :
    Function.Bijective (step A n) :=
  (Nat.bijective_iff_injective_and_card (step A n)).2 ⟨step_injective A n, h⟩

theorem card_K (A : Type*) [AddCommGroup A] (n : ℕ) :
    Nat.card (K A n) = Nat.card (defect A n) * Nat.card (I A n) := by
  calc
    Nat.card (K A n) = Nat.card (defect A n) * Nat.card (imageInLayer A n) :=
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (imageInLayer A n)
    _ = _ :=
      congrArg (Nat.card (defect A n) * ·)
        (Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (image_le_layer A n)).toEquiv)

end TateDefect

#print axioms TateDefect.step_injective
#print axioms TateDefect.step_bijective_of_card_eq
#print axioms TateDefect.card_K
