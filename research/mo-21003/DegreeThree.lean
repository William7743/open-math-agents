import FormalConjectures.Mathoverflow.«21003»

/-! # Rational collisions for bivariate polynomials of total degree at most three

The tangent-line construction for a cubic level set is described by Greg Egan
in https://mathoverflow.net/questions/392283 . Yizhen Chen's answer there
discusses the stronger integer-input problem. Here the domain is the rational
plane. The proof extracts the Hessian condition on the leading binary form by
taking a fifth finite difference along each ray, and handles rational zero
directions by restricting to a line.
-/

namespace WCubic

def cform (a b c d x y : ℚ) : ℚ :=
  a * x^3 + b * x^2 * y + c * x * y^2 + d * y^3

def value (a b c d e f g h i j x y : ℚ) : ℚ :=
  cform a b c d x y + e * x^2 + f * x * y + g * y^2 + h * x + i * y + j

def quadAt (a b c d e f g x y u v : ℚ) : ℚ :=
  3 * a * x * u^2 + b * (u^2 * y + 2 * x * u * v) +
    c * (x * v^2 + 2 * y * u * v) + 3 * d * y * v^2 +
    e * u^2 + f * u * v + g * v^2

def linAt (a b c d e f g h i x y u v : ℚ) : ℚ :=
  3 * a * x^2 * u + b * (x^2 * v + 2 * x * u * y) +
    c * (u * y^2 + 2 * x * y * v) + 3 * d * y^2 * v +
    2 * e * x * u + f * (x * v + u * y) + 2 * g * y * v + h * u + i * v

theorem value_on_line (a b c d e f g h i j x y u v t : ℚ) :
    value a b c d e f g h i j (x + t * u) (y + t * v) =
      value a b c d e f g h i j x y + t * linAt a b c d e f g h i x y u v +
        t^2 * quadAt a b c d e f g x y u v + t^3 * cform a b c d u v := by
  unfold value linAt quadAt cform
  ring

theorem tangent_collision (a b c d e f g h i j x y u v : ℚ)
    (hlin : linAt a b c d e f g h i x y u v = 0)
    (hquad : quadAt a b c d e f g x y u v ≠ 0)
    (hcubic : cform a b c d u v ≠ 0) :
    let t := -(quadAt a b c d e f g x y u v) / cform a b c d u v
    (x + t * u, y + t * v) ≠ (x, y) ∧
      value a b c d e f g h i j (x + t * u) (y + t * v) =
        value a b c d e f g h i j x y := by
  intro t
  have ht : t ≠ 0 := div_ne_zero (neg_ne_zero.mpr hquad) hcubic
  have htc : t * cform a b c d u v = -(quadAt a b c d e f g x y u v) :=
    div_mul_cancel₀ _ hcubic
  constructor
  · intro hp
    have hx : x + t * u = x := congrArg Prod.fst hp
    have hy : y + t * v = y := congrArg Prod.snd hp
    have hu : u = 0 := (mul_eq_zero.mp (add_left_cancel (hx.trans (add_zero x).symm))).resolve_left ht
    have hv : v = 0 := (mul_eq_zero.mp (add_left_cancel (hy.trans (add_zero y).symm))).resolve_left ht
    apply hcubic
    simp [cform, hu, hv]
  · rw [value_on_line, hlin, mul_zero, add_zero]
    calc
      _ = value a b c d e f g h i j x y +
          t^2 * (quadAt a b c d e f g x y u v + t * cform a b c d u v) := by ring
      _ = _ := by rw [htc, add_neg_cancel, mul_zero, add_zero]

theorem not_injective_of_tangent (a b c d e f g h i j x y u v : ℚ)
    (hlin : linAt a b c d e f g h i x y u v = 0)
    (hquad : quadAt a b c d e f g x y u v ≠ 0)
    (hcubic : cform a b c d u v ≠ 0) :
    ¬ Function.Injective (fun p : ℚ × ℚ => value a b c d e f g h i j p.1 p.2) := by
  intro hinj
  obtain ⟨hne, heq⟩ := tangent_collision a b c d e f g h i j x y u v hlin hquad hcubic
  exact hne (hinj heq)

theorem root_collision (a b c d e f g h i j u v : ℚ) (hne : (u, v) ≠ (0, 0))
    (hz : cform a b c d u v = 0) :
    ¬ Function.Injective (fun p : ℚ × ℚ => value a b c d e f g h i j p.1 p.2) := by
  let axis (t : ℚ) : ℚ × ℚ := (t * u, t * v)
  let quadratic := e * u^2 + f * u * v + g * v^2
  let linear := h * u + i * v
  have axis_injective : Function.Injective axis := by
    intro s t hst
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv
        exact hne (by simp [hu, hv])
      exact mul_right_cancel₀ hv (congrArg Prod.snd hst)
    · exact mul_right_cancel₀ hu (congrArg Prod.fst hst)
  have axis_value (t : ℚ) : value a b c d e f g h i j (axis t).1 (axis t).2 =
      quadratic * t^2 + linear * t + j := by
    calc
      _ = t^3 * cform a b c d u v + (quadratic * t^2 + linear * t + j) := by
        dsimp [axis, value, cform, quadratic, linear]
        ring
      _ = _ := by rw [hz, mul_zero, zero_add]
  intro injective
  by_cases hquadratic : quadratic = 0
  · by_cases hlinear : linear = 0
    · have hcollision : value a b c d e f g h i j (axis 0).1 (axis 0).2 =
          value a b c d e f g h i j (axis 1).1 (axis 1).2 := by
        rw [axis_value, axis_value, hquadratic, hlinear]
        simp
      have h01 : (0 : ℚ) = 1 := axis_injective (injective hcollision)
      norm_num at h01
    · let t := (value a b c d e f g h i j (-v) u - j) / linear
      have hcollision : value a b c d e f g h i j (axis t).1 (axis t).2 =
          value a b c d e f g h i j ((-v, u) : ℚ × ℚ).1 ((-v, u) : ℚ × ℚ).2 := by
        rw [axis_value, hquadratic, zero_mul, zero_add]
        dsimp [t]
        field_simp [hlinear]
        ring
      have hpoint : axis t = (-v, u) := injective hcollision
      have hfirst : t * u = -v := congrArg Prod.fst hpoint
      have hsecond : t * v = u := congrArg Prod.snd hpoint
      have hsquares : u^2 + v^2 = 0 := by
        calc
          _ = (t * v) * u - (t * u) * v := by rw [hfirst, hsecond]; ring
          _ = _ := by ring
      have hu : u * u = 0 := by nlinarith only [hsquares, sq_nonneg u, sq_nonneg v]
      have hv : v * v = 0 := by nlinarith only [hsquares, sq_nonneg u, sq_nonneg v]
      exact hne (by simp [(mul_eq_zero.mp hu).elim id id, (mul_eq_zero.mp hv).elim id id])
  · let s := -linear / (2 * quadratic)
    have hs : 2 * quadratic * s + linear = 0 := by
      dsimp [s]
      field_simp [hquadratic]
      ring
    have hcollision : value a b c d e f g h i j (axis (s + 1)).1 (axis (s + 1)).2 =
        value a b c d e f g h i j (axis (s - 1)).1 (axis (s - 1)).2 := by
      rw [axis_value, axis_value]
      apply sub_eq_zero.mp
      calc
        _ = 2 * (2 * quadratic * s + linear) := by ring
        _ = _ := by rw [hs, mul_zero]
    have heq : s + 1 = s - 1 := axis_injective (injective hcollision)
    linarith

/-- Fifth forward difference of a quadratic form on a quadratic vector. -/
private theorem degree_five (A B C e f g u v w p r s : ℚ)
    (h : ∀ t : ℚ,
      (A*t+e)*(u*t^2+v*t+w)^2 +
      (B*t+f)*(u*t^2+v*t+w)*(p*t^2+r*t+s) +
      (C*t+g)*(p*t^2+r*t+s)^2 = 0) :
    A*u^2+B*u*p+C*p^2 = 0 := by
  linear_combination ((h 5)-5*(h 4)+10*(h 3)-10*(h 2)+5*(h 1)-(h 0))/120

private def tx (b c d f g i x y : ℚ) :=
  b*x^2+2*c*x*y+3*d*y^2+f*x+2*g*y+i
private def ty (a b c e f h x y : ℚ) :=
  -(3*a*x^2+2*b*x*y+c*y^2+2*e*x+f*y+h)

theorem no_cubic_injection (a b c d e f g h i j : ℚ) :
    ¬Function.Injective (fun p : ℚ×ℚ => value a b c d e f g h i j p.1 p.2) := by
  intro inj
  have nonzero (u v : ℚ) (huv : (u,v) ≠ (0,0)) : cform a b c d u v ≠ 0 := by
    intro hz
    exact root_collision a b c d e f g h i j u v huv hz inj
  have flat (x y : ℚ) : quadAt a b c d e f g x y (tx b c d f g i x y) (ty a b c e f h x y) = 0 := by
    by_contra hq
    let u := tx b c d f g i x y
    let v := ty a b c e f h x y
    have huv : (u,v) ≠ (0,0) := by
      intro hz
      apply hq
      change quadAt a b c d e f g x y u v = 0
      have hu : u = 0 := congrArg Prod.fst hz
      have hv : v = 0 := congrArg Prod.snd hz
      simp [hu,hv,quadAt]
    have hl : linAt a b c d e f g h i x y u v = 0 := by unfold linAt u v tx ty; ring
    exact not_injective_of_tangent a b c d e f g h i j x y u v hl hq (nonzero u v huv) inj
  have curvature (x y : ℚ) :
      3*cform a b c d x y*((3*a*c-b^2)*x^2+(9*a*d-b*c)*x*y+(3*b*d-c^2)*y^2)=0 := by
    let U := b*x^2+2*c*x*y+3*d*y^2
    let V := -(3*a*x^2+2*b*x*y+c*y^2)
    let u := f*x+2*g*y
    let v := -(2*e*x+f*y)
    have hu (t : ℚ) : tx b c d f g i (t*x) (t*y) = U*t^2+u*t+i := by unfold tx U u; ring
    have hv (t : ℚ) : ty a b c e f h (t*x) (t*y) = V*t^2+v*t+(-h) := by unfold ty V v; ring
    let A := 3*a*x+b*y
    let B := 2*b*x+2*c*y
    let C := c*x+3*d*y
    have hform (t z w : ℚ) : quadAt a b c d e f g (t*x) (t*y) z w =
        (A*t+e)*z^2+(B*t+f)*z*w+(C*t+g)*w^2 := by unfold quadAt A B C; ring
    have htop := degree_five A B C e f g U u i V v (-h) (fun t => by
      simpa only [hform,hu,hv] using flat (t*x) (t*y))
    calc
      _ = A*U^2+B*U*V+C*V^2 := by unfold A B C U V cform; ring
      _ = 0 := htop
  have vanishes (x y : ℚ) (hp : (x,y) ≠ (0,0)) :
      (3*a*c-b^2)*x^2+(9*a*d-b*c)*x*y+(3*b*d-c^2)*y^2=0 :=
    (mul_eq_zero.mp (curvature x y)).resolve_left (mul_ne_zero (by norm_num) (nonzero x y hp))
  have h1 := vanishes 1 0 (by decide)
  have h2 := vanishes 0 1 (by decide)
  have h3 := vanishes 1 1 (by decide)
  norm_num at h1 h2 h3
  have ha : a ≠ 0 := by simpa [cform] using nonzero 1 0 (by decide)
  have hr : (-b,3*a) ≠ (0,0) := by
    intro hh
    have hh' : 3*a = 0 := congrArg Prod.snd hh
    exact ha (by linarith)
  apply nonzero (-b) (3*a) hr
  unfold cform
  linear_combination (-2*a*b)*h1+3*a^2*(h3-h1-h2)

end WCubic

namespace WCubic

private noncomputable def cubicExponent (e : ℕ × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![e.1, e.2]

@[simp] private lemma cubicExponent_zero (e : ℕ × ℕ) :
    cubicExponent e 0 = e.1 := by
  change Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm ![e.1, e.2]) 0 = e.1
  simp

@[simp] private lemma cubicExponent_one (e : ℕ × ℕ) :
    cubicExponent e 1 = e.2 := by
  change Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm ![e.1, e.2]) 1 = e.2
  simp

private def cubicPowers : Finset (ℕ × ℕ) :=
  {(3, 0), (2, 1), (1, 2), (0, 3), (2, 0), (1, 1), (0, 2), (1, 0), (0, 1), (0, 0)}

theorem exists_value_of_totalDegree_le_three (p : MvPolynomial (Fin 2) ℚ)
    (hp : p.totalDegree ≤ 3) :
    ∃ a b c d e f g h i j : ℚ, ∀ x y : ℚ,
      MvPolynomial.eval ![x, y] p = value a b c d e f g h i j x y := by
  classical
  let C (e : ℕ × ℕ) := p.coeff (cubicExponent e)
  have hinj : Function.Injective cubicExponent := by
    intro e e' he
    apply Prod.ext
    · simpa using congrArg (fun s : Fin 2 →₀ ℕ => s 0) he
    · simpa using congrArg (fun s : Fin 2 →₀ ℕ => s 1) he
  have hsupp : p.support ⊆ cubicPowers.image cubicExponent := by
    intro s hs
    have hdegree := (MvPolynomial.le_totalDegree hs).trans hp
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdegree
    have hmem : (s 0, s 1) ∈ cubicPowers := by
      simp [cubicPowers, Prod.mk.injEq]
      omega
    have heq : cubicExponent (s 0, s 1) = s := by
      ext z
      fin_cases z <;> simp
    rw [← heq]
    exact Finset.mem_image_of_mem cubicExponent hmem
  refine ⟨C (3, 0), C (2, 1), C (1, 2), C (0, 3), C (2, 0), C (1, 1), C (0, 2),
    C (1, 0), C (0, 1), C (0, 0), ?_⟩
  intro x y
  calc
    MvPolynomial.eval ![x, y] p = ∑ s ∈ p.support, p.coeff s * (x ^ s 0 * y ^ s 1) := by
      simp [MvPolynomial.eval_eq', Fin.prod_univ_two]
    _ = ∑ s ∈ cubicPowers.image cubicExponent, p.coeff s * (x ^ s 0 * y ^ s 1) := by
      apply Finset.sum_subset hsupp
      intro s _ hs
      simp [MvPolynomial.notMem_support_iff.mp hs]
    _ = ∑ e ∈ cubicPowers, C e * (x ^ e.1 * y ^ e.2) := by
      rw [Finset.sum_image hinj.injOn]
      simp [C]
    _ = value (C (3, 0)) (C (2, 1)) (C (1, 2)) (C (0, 3)) (C (2, 0)) (C (1, 1))
          (C (0, 2)) (C (1, 0)) (C (0, 1)) (C (0, 0)) x y := by
      simp [cubicPowers, Finset.sum_insert, value, cform]
      ring

theorem not_injective_of_totalDegree_le_three (F : MvPolynomial (Fin 2) ℚ)
    (hF : F.totalDegree ≤ 3) : ¬ Function.Injective (fun z => MvPolynomial.eval z F) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,H⟩ := exists_value_of_totalDegree_le_three F hF
  intro hinj
  apply no_cubic_injection a b c d e f g h i j
  intro p r he
  have eq : (![p.1,p.2] : Fin 2 → ℚ) = ![r.1,r.2] := hinj (by simpa only [H] using he)
  exact Prod.ext (congrFun eq 0) (congrFun eq 1)

theorem four_le_totalDegree_of_bijective (F : MvPolynomial (Fin 2) ℚ)
    (hF : Function.Bijective (fun z => MvPolynomial.eval z F)) : 4 ≤ F.totalDegree := by
  by_contra! h
  exact not_injective_of_totalDegree_le_three F (by omega) hF.injective

/-- Restricting the search to total degree at least four preserves the registered question. -/
theorem target_iff_degree_at_least_four :
    (type_of% @Mathoverflow21003.mathoverflow_21003) ↔
      ∃ F : MvPolynomial (Fin 2) ℚ, 4 ≤ F.totalDegree ∧
        Function.Bijective (fun z => MvPolynomial.eval z F) := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨F, four_le_totalDegree_of_bijective F hF, hF⟩
  · rintro ⟨F, _, hF⟩
    exact ⟨F, hF⟩

end WCubic
