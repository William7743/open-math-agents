import OMAReductions.R_mo_151774_R1

-- Credit: @William7743

namespace OMA.S_mo_151774

open scoped ENNReal

universe u

noncomputable section

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

/-- Pullback along an equivalence of indices is a linear isometry on square-summable functions. -/
def hilbertReindex {G H : Type*} (e : H ≃ G) : Hilbert G →ₗᵢ[ℂ] Hilbert H where
  toLinearMap :=
    { toFun := fun f => ⟨fun x => f (e x),
        (memℓp_gen_iff two_toReal_pos).2
          (e.summable_iff.2 ((lp.memℓp f).summable two_toReal_pos))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos f]
    exact congrArg (fun s : ℝ => s ^ (1 / (2 : ℝ≥0∞).toReal))
      (e.tsum_eq fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal)

@[simp]
theorem hilbertReindex_apply {G H : Type*} (e : H ≃ G) (f : Hilbert G) (x : H) :
    hilbertReindex e f x = f (e x) := rfl

variable {G : Type u} [Group G]

/-- Translation by a group element on the Hilbert space of its left regular representation. -/
def leftRegularOperator (g : G) : Hilbert G →L[ℂ] Hilbert G :=
  (hilbertReindex (Equiv.mulLeft g⁻¹)).toContinuousLinearMap

@[simp]
theorem leftRegularOperator_apply (g : G) (f : Hilbert G) (x : G) :
    leftRegularOperator g f x = f (g⁻¹ * x) := rfl

theorem leftRegularOperator_mem (g : G) : leftRegularOperator g ∈ reducedGroupAlgebra G :=
  (Subalgebra.le_topologicalClosure _) (Algebra.subset_adjoin ⟨g, fun _ _ => rfl⟩)

/-- The group maps multiplicatively into its reduced group algebra by left translation. -/
def leftRegularHom : G →* ↥(reducedGroupAlgebra G) where
  toFun g := ⟨leftRegularOperator g, leftRegularOperator_mem g⟩
  map_one' := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro f
    apply lp.ext
    funext x
    change f ((1 : G)⁻¹ * x) = f x
    simp
  map_mul' g h := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro f
    apply lp.ext
    funext x
    change f ((g * h)⁻¹ * x) = f (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

@[simp]
theorem leftRegularHom_apply (g : G) (f : Hilbert G) (x : G) :
    (leftRegularHom g : Hilbert G →L[ℂ] Hilbert G) f x = f (g⁻¹ * x) := rfl

/-- The generators in the definition of the reduced group algebra are exactly the left translations. -/
theorem leftRegularHom_range :
    Set.range (fun g : G => (leftRegularHom g : Hilbert G →L[ℂ] Hilbert G)) =
      {T | ∃ g : G, ∀ (f : Hilbert G) (x : G), T f x = f (g⁻¹ * x)} := by
  ext T
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, leftRegularHom_apply g⟩
  · rintro ⟨g, hg⟩
    refine ⟨g, ContinuousLinearMap.ext fun f => lp.ext ?_⟩
    exact funext fun x => (hg f x).symm

/-- An operator commuting with every left translation commutes with the whole reduced group algebra. -/
theorem commute_of_leftRegularHom_commute (a : Hilbert G →L[ℂ] Hilbert G)
    (h : ∀ g : G, Commute a (leftRegularHom g : Hilbert G →L[ℂ] Hilbert G))
    (b : ↥(reducedGroupAlgebra G)) : Commute a (b : Hilbert G →L[ℂ] Hilbert G) := by
  have hle : reducedGroupAlgebra G ≤ Subalgebra.centralizer ℂ {a} := by
    unfold reducedGroupAlgebra
    rw [← leftRegularHom_range]
    refine Subalgebra.topologicalClosure_minimal (Algebra.adjoin_le ?_) ?_
    · rintro _ ⟨g, rfl⟩
      exact (Subalgebra.mem_centralizer_iff ℂ).2 (fun x hx => by
        obtain rfl := Set.mem_singleton_iff.1 hx
        exact (h g).eq)
    · exact Set.isClosed_centralizer {a}
  exact ((Subalgebra.mem_centralizer_iff ℂ).1 (hle b.prop)) a (Set.mem_singleton a)

/-- Commuting with the left translations characterizes centrality inside the reduced group algebra. -/
theorem commute_all_of_leftRegularHom_commute (a : ↥(reducedGroupAlgebra G))
    (h : ∀ g : G, Commute a (leftRegularHom g)) (b : ↥(reducedGroupAlgebra G)) :
    Commute a b := by
  apply Subtype.ext
  have h' (g : G) : Commute (a : Hilbert G →L[ℂ] Hilbert G)
      (leftRegularHom g : Hilbert G →L[ℂ] Hilbert G) :=
    congrArg (fun c : ↥(reducedGroupAlgebra G) => (c : Hilbert G →L[ℂ] Hilbert G)) (h g).eq
  exact (commute_of_leftRegularHom_commute (a : Hilbert G →L[ℂ] Hilbert G) h' b).eq

end

end OMA.S_mo_151774

namespace KernelAverage

open scoped BigOperators

universe u v

variable {G : Type u} [Group G] {A : Type v} [Semiring A] [Algebra ℂ A]
variable (N : Subgroup G) [Finite N] (ρ : G →* A)

/-- The normalized average of the image of a finite subgroup. -/
noncomputable def average : A :=
  letI := Fintype.ofFinite N
  (Nat.card N : ℂ)⁻¹ • ∑ k : N, ρ (k : G)

theorem average_mul_mem (k : N) : average N ρ * ρ (k : G) = average N ρ := by
  let _ := Fintype.ofFinite N
  unfold average
  rw [smul_mul_assoc, Finset.sum_mul]
  apply congrArg ((Nat.card N : ℂ)⁻¹ • ·)
  exact Fintype.sum_equiv (Equiv.mulRight k) _ _ fun j =>
    (map_mul ρ (j : G) (k : G)).symm

theorem average_mul_self : average N ρ * average N ρ = average N ρ := by
  let _ := Fintype.ofFinite N
  have hN : (Nat.card N : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero
  conv_lhs =>
    arg 2
    unfold average
  rw [mul_smul_comm, Finset.mul_sum]
  simp only [average_mul_mem, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ hN, one_smul]

theorem average_commute [N.Normal] (g : G) : Commute (average N ρ) (ρ g) := by
  let _ := Fintype.ofFinite N
  show average N ρ * ρ g = ρ g * average N ρ
  unfold average
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  apply congrArg ((Nat.card N : ℂ)⁻¹ • ·)
  symm
  refine Fintype.sum_equiv (MulAut.conjNormal g : MulAut N).toEquiv _ _ fun k => ?_
  change ρ g * ρ (k : G) = ρ (↑(MulAut.conjNormal g k)) * ρ g
  rw [← map_mul, ← map_mul, MulAut.conjNormal_apply]
  simp [mul_assoc]

end KernelAverage

namespace OMA.KernelBlockResearch

open OMA.S_mo_151774
open scoped ENNReal
universe u v

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The projection onto vectors fixed by every kernel translation. -/
noncomputable def kernelProjection {G Q : Type*} [Group G] [Group Q]
    (q : G →* Q) [Finite q.ker] : ↥(reducedGroupAlgebra G) :=
  KernelAverage.average q.ker leftRegularHom

theorem projection_idem {G Q : Type*} [Group G] [Group Q]
    (q : G →* Q) [Finite q.ker] :
    kernelProjection q * kernelProjection q = kernelProjection q :=
  KernelAverage.average_mul_self _ _

theorem projection_central {G Q : Type*} [Group G] [Group Q]
    (q : G →* Q) [Finite q.ker] (a : ↥(reducedGroupAlgebra G)) :
    Commute (kernelProjection q) a :=
  commute_all_of_leftRegularHom_commute _ (KernelAverage.average_commute q.ker _) a

theorem projection_eq_one {G Q : Type*} [Group G] [Group Q]
    (q : G →* Q) [Finite q.ker] [Subsingleton q.ker] : kernelProjection q = 1 := by
  classical
  letI := Fintype.ofFinite q.ker
  have single : (Finset.univ : Finset q.ker) = {1} := by
    ext k
    simp [Subsingleton.elim k 1]
  change (Nat.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, leftRegularHom (k : G) = 1
  rw [Nat.card_of_subsingleton (1 : q.ker), single]
  simp

end OMA.KernelBlockResearch

namespace OMA.S_mo_151774

open scoped ENNReal BigOperators

noncomputable section

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace QuotientHilbert

private theorem two_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

variable {G Q : Type*} [Group G] [Group Q]
variable (q : G →* Q) (hq : Function.Surjective q)

/-- Each fibre is indexed by left multiplication of its chosen representative by the kernel. -/
private def coordinates : G ≃ Q × q.ker where
  toFun x := ⟨q x, ⟨x / Function.surjInv hq (q x),
    (q.div_mem_ker_iff).2 (Function.surjInv_eq hq _).symm⟩⟩
  invFun y := (y.2 : G) * Function.surjInv hq y.1
  left_inv x := div_mul_cancel x _
  right_inv := by
    rintro ⟨y, k⟩
    have hy : q ((k : G) * Function.surjInv hq y) = y := by
      rw [map_mul, MonoidHom.mem_ker.1 k.property, one_mul]
      exact Function.surjInv_eq hq y
    apply Prod.ext hy
    apply Subtype.ext
    change (k : G) * Function.surjInv hq y /
      Function.surjInv hq (q ((k : G) * Function.surjInv hq y)) = k
    rw [hy, mul_div_cancel_right]

variable [Finite q.ker]

private theorem summable_coordinates (f : Hilbert Q) :
    Summable (fun y : Q × q.ker => ‖f y.1‖ ^ (2 : ℝ≥0∞).toReal) := by
  let _ := Fintype.ofFinite q.ker
  apply (summable_prod_of_nonneg (fun y : Q × q.ker =>
    Real.rpow_nonneg (norm_nonneg (f y.1)) _)).2
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    ((lp.memℓp f).summable two_pos).mul_left (Fintype.card q.ker : ℝ)

private def pullVector (f : Hilbert Q) : Hilbert G :=
  ⟨fun x => f (q x), (memℓp_gen_iff two_pos).2
    ((coordinates q hq).summable_iff.2 (summable_coordinates q f))⟩

private theorem pullVector_bound (f : Hilbert Q) :
    ‖pullVector q hq f‖ ≤ Real.sqrt (Nat.card q.ker) * ‖f‖ := by
  let _ := Fintype.ofFinite q.ker
  refine lp.norm_le_of_tsum_le two_pos (C := Real.sqrt (Nat.card q.ker) * ‖f‖) (by positivity) ?_
  change (∑' x : G, ‖f (q x)‖ ^ (2 : ℝ≥0∞).toReal) ≤
    (Real.sqrt (Nat.card q.ker) * ‖f‖) ^ (2 : ℝ≥0∞).toReal
  calc
    _ = ∑' y : Q × q.ker, ‖f y.1‖ ^ (2 : ℝ≥0∞).toReal := (coordinates q hq).tsum_eq _
    _ = (Nat.card q.ker : ℝ) * ∑' y : Q, ‖f y‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [(summable_coordinates q f).tsum_prod]
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Nat.card_eq_fintype_card]
      exact tsum_mul_left
    _ ≤ _ := by
      rw [← lp.norm_rpow_eq_tsum two_pos f]
      norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow, Real.sq_sqrt (by positivity :
        0 ≤ (Nat.card q.ker : ℝ)), le_refl]

/-- Pull back square-summable functions along a surjection with finite kernel. -/
def pullback : Hilbert Q →L[ℂ] Hilbert G :=
  LinearMap.mkContinuous
    { toFun := pullVector q hq
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (Real.sqrt (Nat.card q.ker)) (pullVector_bound q hq)

@[simp] theorem pullback_apply (f : Hilbert Q) (x : G) :
    pullback q hq f x = f (q x) := rfl

theorem pullback_injective : Function.Injective (pullback q hq) := by
  intro f g h
  apply lp.ext
  funext y
  obtain ⟨x, rfl⟩ := hq y
  exact congrArg (fun F : Hilbert G => F x) h

/-- A pair of operators implementing the corresponding left translations intertwines pullback. -/
theorem intertwines (g : G) (T : Hilbert G →L[ℂ] Hilbert G) (S : Hilbert Q →L[ℂ] Hilbert Q)
    (hT : ∀ f x, T f x = f (g⁻¹ * x)) (hS : ∀ f y, S f y = f ((q g)⁻¹ * y)) :
    T.comp (pullback q hq) = (pullback q hq).comp S := by
  ext f : 1
  apply lp.ext
  funext x
  change T (pullback q hq f) x = pullback q hq (S f) x
  simp [hT, hS]

private theorem restrict_sum_le {X Y : Type*} (e : X ↪ Y) (f : Hilbert Y) (s : Finset X) :
    ∑ x ∈ s, ‖f (e x)‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
  calc
    _ = ∑ y ∈ s.map e, ‖f y‖ ^ (2 : ℝ≥0∞).toReal :=
      (Finset.sum_map s e (fun y => ‖f y‖ ^ (2 : ℝ≥0∞).toReal)).symm
    _ ≤ _ := lp.sum_rpow_le_norm_rpow two_pos f (s.map e)

private def restrictVector {X Y : Type*} (e : X ↪ Y) (f : Hilbert Y) : Hilbert X :=
  ⟨fun x => f (e x), memℓp_gen' (restrict_sum_le e f)⟩

private def restrict {X Y : Type*} (e : X ↪ Y) : Hilbert Y →L[ℂ] Hilbert X :=
  LinearMap.mkContinuous
    { toFun := restrictVector e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun f => by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le two_pos (norm_nonneg f) (restrict_sum_le e f))

private def translatedSection (k : q.ker) : Q ↪ G where
  toFun y := (k : G) * Function.surjInv hq y
  inj' := fun _ _ h => Function.injective_surjInv hq (mul_left_cancel h)

/-- Average a square-summable function over each fibre of the quotient. -/
def pushdown : Hilbert G →L[ℂ] Hilbert Q :=
  letI := Fintype.ofFinite q.ker
  (Nat.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, restrict (translatedSection q hq k)

theorem pushdown_apply (f : Hilbert G) (y : Q) :
    letI := Fintype.ofFinite q.ker
    pushdown q hq f y =
      (Nat.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, f ((k : G) * Function.surjInv hq y) := by
  let _ := Fintype.ofFinite q.ker
  let E := lp.evalCLM ℂ (fun _ : Q => ℂ) 2 y
  change E (pushdown q hq f) = _
  simp only [pushdown, smul_apply, sum_apply, map_smul, map_sum] <;> rfl

theorem pushdown_pullback : (pushdown q hq).comp (pullback q hq) = ContinuousLinearMap.id ℂ _ := by
  let _ := Fintype.ofFinite q.ker
  ext f : 1
  apply lp.ext
  funext y
  change pushdown q hq (pullback q hq f) y = f y
  have hn : (Nat.card q.ker : ℂ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
    exact Fintype.card_ne_zero
  simp only [pushdown_apply, pullback_apply, map_mul, MonoidHom.mem_ker.1 (Subtype.property _),
    one_mul, Function.surjInv_eq, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn,
    one_smul]

/-- Pulling back the fibre average is the average of the left translations by the kernel. -/
theorem pullback_pushdown_apply (f : Hilbert G) (x : G) :
    letI := Fintype.ofFinite q.ker
    pullback q hq (pushdown q hq f) x =
      (Nat.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, f ((k : G)⁻¹ * x) := by
  let _ := Fintype.ofFinite q.ker
  simp only [pullback_apply, pushdown_apply]
  apply congrArg ((Nat.card q.ker : ℂ)⁻¹ • ·)
  symm
  let e : q.ker ≃ q.ker := (Equiv.inv q.ker).trans (Equiv.mulRight ((coordinates q hq x).2))
  refine Fintype.sum_equiv e _ _ (fun k => ?_)
  change f ((k : G)⁻¹ * x) =
    f (((k : G)⁻¹ * (x / Function.surjInv hq (q x))) * Function.surjInv hq (q x))
  rw [mul_assoc, div_mul_cancel]

end QuotientHilbert
end
end OMA.S_mo_151774

namespace KernelSandwich

variable {𝕜 H K : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]
  [NormedAddCommGroup K] [NormedSpace 𝕜 K]

/-- A split pair of operators transports an algebra onto a corner of a second algebra
when both operator compressions preserve membership and the corner projection is central. -/
theorem exists_continuous_sandwich
    (A : Subalgebra 𝕜 (H →L[𝕜] H)) (B : Subalgebra 𝕜 (K →L[𝕜] K))
    (U : H →L[𝕜] K) (V : K →L[𝕜] H) (hVU : V.comp U = ContinuousLinearMap.id 𝕜 H)
    (p : B) (hp : (p : K →L[𝕜] K) = U.comp V)
    (hUp : ∀ a ∈ A, U.comp (a.comp V) ∈ B)
    (hDown : ∀ b ∈ B, V.comp (b.comp U) ∈ A)
    (hCentral : ∀ x : B, Commute p x) :
    ∃ F : A → B, Continuous F ∧ F 1 = p ∧
      (∀ a b, F (a * b) = F a * F b) ∧
      ∀ x, p * x = x → ∃ y, F y = x := by
  let F : A → B := fun a => ⟨U.comp (a.val.comp V), hUp a.val a.property⟩
  have hLeft (z : H) : V (U z) = z := DFunLike.congr_fun hVU z
  have hProj (z : K) : p.val z = U (V z) := DFunLike.congr_fun hp z
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_subtype_val.clm_comp_const V).const_clm_comp U).subtype_mk _
  · apply Subtype.ext
    change U.comp ((1 : H →L[𝕜] H).comp V) = p.val
    exact hp.symm
  · intro a b
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    change U (a.val (b.val (V z))) = U (a.val (V (U (b.val (V z)))))
    rw [hLeft]
  · intro x hx
    have hRight : x * p = x := (hCentral x).eq.symm.trans hx
    let y : A := ⟨V.comp (x.val.comp U), hDown x.val x.property⟩
    refine ⟨y, ?_⟩
    calc
      F y = p * (x * p) := by
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        intro z
        change U (V (x.val (U (V z)))) = p.val (x.val (p.val z))
        rw [hProj, hProj]
      _ = x := by rw [hRight, hx]

end KernelSandwich

namespace OMA.S_mo_151774

open scoped ENNReal

noncomputable section

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private def sandwich {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]
    (U : H →L[ℂ] K) (V : K →L[ℂ] H) :
    (H →L[ℂ] H) →L[ℂ] (K →L[ℂ] K) :=
  (ContinuousLinearMap.compL ℂ K H K U).comp
    ((ContinuousLinearMap.compL ℂ K H H).flip V)

private theorem maps_reducedGroupAlgebra {Q G : Type*} [Group Q] [Group G]
    (S : (Hilbert Q →L[ℂ] Hilbert Q) →L[ℂ] (Hilbert G →L[ℂ] Hilbert G))
    (hOne : S 1 ∈ reducedGroupAlgebra G)
    (hGen : ∀ q : Q, S (leftRegularOperator q) ∈ reducedGroupAlgebra G)
    (hMul : ∀ x ∈ reducedGroupAlgebra Q, ∀ y ∈ reducedGroupAlgebra Q,
      S (x * y) = S x * S y) :
    ∀ a ∈ reducedGroupAlgebra Q, S a ∈ reducedGroupAlgebra G := by
  let s : Set (Hilbert Q →L[ℂ] Hilbert Q) :=
    Set.range (fun q : Q => (leftRegularHom q : Hilbert Q →L[ℂ] Hilbert Q))
  have hClosure : (Algebra.adjoin ℂ s).topologicalClosure = reducedGroupAlgebra Q := by
    unfold reducedGroupAlgebra
    rw [← leftRegularHom_range]
  have hClosed : IsClosed (reducedGroupAlgebra G : Set (Hilbert G →L[ℂ] Hilbert G)) := by
    unfold reducedGroupAlgebra
    rw [Subalgebra.topologicalClosure_coe]
    exact isClosed_closure
  have hLe : Algebra.adjoin ℂ s ≤ reducedGroupAlgebra Q := by
    rw [← hClosure]
    exact Subalgebra.le_topologicalClosure _
  have hAdjoin (x : Hilbert Q →L[ℂ] Hilbert Q) (hx : x ∈ Algebra.adjoin ℂ s) :
      S x ∈ reducedGroupAlgebra G := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      exact hGen q
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul]
      exact Subalgebra.smul_mem _ hOne c
    | add x y hx hy hSx hSy =>
      rw [map_add]
      exact add_mem hSx hSy
    | mul x y hx hy hSx hSy =>
      rw [hMul x (hLe hx) y (hLe hy)]
      exact mul_mem hSx hSy
  intro a ha
  rw [← hClosure] at ha
  exact closure_minimal hAdjoin (hClosed.preimage S.continuous) ha

/-- A split pair of operators with central range projection transports both reduced
group algebras once the two compressions preserve their respective generators. -/
theorem compression_mem {Q G : Type*} [Group Q] [Group G]
    (U : Hilbert Q →L[ℂ] Hilbert G) (V : Hilbert G →L[ℂ] Hilbert Q)
    (hVU : V.comp U = ContinuousLinearMap.id ℂ (Hilbert Q))
    (hUV : U.comp V ∈ reducedGroupAlgebra G)
    (hCentral : ∀ b ∈ reducedGroupAlgebra G, Commute (U.comp V) b)
    (hUp : ∀ q : Q, U.comp ((leftRegularOperator q).comp V) ∈ reducedGroupAlgebra G)
    (hDown : ∀ g : G, V.comp ((leftRegularOperator g).comp U) ∈ reducedGroupAlgebra Q) :
    (∀ a ∈ reducedGroupAlgebra Q, U.comp (a.comp V) ∈ reducedGroupAlgebra G) ∧
      (∀ b ∈ reducedGroupAlgebra G, V.comp (b.comp U) ∈ reducedGroupAlgebra Q) := by
  have hLeft (z : Hilbert Q) : V (U z) = z := DFunLike.congr_fun hVU z
  constructor
  · change ∀ a ∈ reducedGroupAlgebra Q, sandwich U V a ∈ reducedGroupAlgebra G
    refine maps_reducedGroupAlgebra (sandwich U V) hUV hUp ?_
    intro x _ y _
    apply ContinuousLinearMap.ext
    intro z
    change U (x (y (V z))) = U (x (V (U (y (V z)))))
    rw [hLeft]
  · change ∀ b ∈ reducedGroupAlgebra G, sandwich V U b ∈ reducedGroupAlgebra Q
    have hOne : sandwich V U 1 ∈ reducedGroupAlgebra Q := by
      change V.comp U ∈ reducedGroupAlgebra Q
      rw [hVU]
      exact (reducedGroupAlgebra Q).one_mem
    refine maps_reducedGroupAlgebra (sandwich V U) hOne hDown ?_
    intro x _ y hy
    apply ContinuousLinearMap.ext
    intro z
    have hCommute : U (V (y (U z))) = y (U (V (U z))) :=
      DFunLike.congr_fun (hCentral y hy).eq (U z)
    rw [hLeft] at hCommute
    change V (x (y (U z))) = V (x (U (V (y (U z)))))
    rw [hCommute]

end

end OMA.S_mo_151774

namespace OMA.KernelBlockResearch

open OMA.S_mo_151774
open scoped ENNReal
universe u v
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem kernelProjection_apply {G Q : Type*} [Group G] [Group Q] (q : G →* Q)
    [Finite q.ker] (f : Hilbert G) (x : G) :
    letI := Fintype.ofFinite q.ker
    (kernelProjection q : Hilbert G →L[ℂ] Hilbert G) f x =
      (Nat.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, f ((k : G)⁻¹ * x) := by
  letI := Fintype.ofFinite q.ker
  let ev : ↥(reducedGroupAlgebra G) →ₗ[ℂ] ℂ :=
    { toFun := fun a => a.val f x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change ev ((Nat.card q.ker : ℂ)⁻¹ • ∑ k : q.ker, leftRegularHom (k : G)) = _
  rw [map_smul, map_sum]
  rfl

/-- Pullback along a finite-kernel quotient identifies the trivial kernel block. -/
theorem quotient_corner {G : Type u} {Q : Type v} [Group G] [Group Q]
    (q : G →* Q) (hq : Function.Surjective q) [Finite q.ker] :
    ∃ F : ↥(reducedGroupAlgebra Q) → ↥(reducedGroupAlgebra G),
      Continuous F ∧ F 1 = kernelProjection q ∧ (∀ a b, F (a*b) = F a * F b) ∧
      ∀ x, kernelProjection q * x = x → ∃ b, F b = x := by
  let U := QuotientHilbert.pullback q hq
  let V := QuotientHilbert.pushdown q hq
  let p := kernelProjection q
  have hVU : V.comp U = ContinuousLinearMap.id ℂ _ := QuotientHilbert.pushdown_pullback q hq
  have hp : p.val = U.comp V := by
    ext f : 1
    apply lp.ext
    funext x
    exact (kernelProjection_apply q f x).trans (QuotientHilbert.pullback_pushdown_apply q hq f x).symm
  have hShift (g : G) : (leftRegularOperator g).comp U = U.comp (leftRegularOperator (q g)) :=
    QuotientHilbert.intertwines q hq g _ _ (leftRegularOperator_apply g) (leftRegularOperator_apply (q g))
  have hUp (h : Q) : U.comp ((leftRegularOperator h).comp V) ∈ reducedGroupAlgebra G := by
    obtain ⟨g,rfl⟩ := hq h
    have he : U.comp ((leftRegularOperator (q g)).comp V) = leftRegularOperator g * p.val := by
      calc
        _ = (U.comp (leftRegularOperator (q g))).comp V := rfl
        _ = ((leftRegularOperator g).comp U).comp V := congrArg (fun T => T.comp V) (hShift g).symm
        _ = _ := by rw [hp] <;> rfl
    rw [he]
    exact (reducedGroupAlgebra G).mul_mem (leftRegularOperator_mem g) p.property
  have hDown (g : G) : V.comp ((leftRegularOperator g).comp U) ∈ reducedGroupAlgebra Q := by
    have he : V.comp ((leftRegularOperator g).comp U) = leftRegularOperator (q g) := by
      calc
        _ = V.comp (U.comp (leftRegularOperator (q g))) := congrArg (fun T => V.comp T) (hShift g)
        _ = (V.comp U).comp (leftRegularOperator (q g)) := rfl
        _ = _ := by rw [hVU] <;> rfl
    rw [he]
    exact leftRegularOperator_mem (q g)
  have hc (b : Hilbert G →L[ℂ] Hilbert G) (hb : b ∈ reducedGroupAlgebra G) :
      Commute (U.comp V) b := by
    rw [← hp]
    exact congrArg (fun a : ↥(reducedGroupAlgebra G) => a.val) (projection_central q ⟨b,hb⟩).eq
  obtain ⟨hup,hdown⟩ := compression_mem U V hVU (hp ▸ p.property) hc hUp hDown
  exact KernelSandwich.exists_continuous_sandwich _ _ U V hVU p hp hup hdown (projection_central q)

end OMA.KernelBlockResearch

open OMA.KernelBlockResearch
theorem OMA.solution : OMA.R_mo_151774_R1.H1 := by
  intro G Q _ _ _ _ q hq _
  refine ⟨kernelProjection q, kernelProjection_apply q, projection_idem q,
    projection_central q, ?_, quotient_corner q hq⟩
  intro h
  exact projection_eq_one q
