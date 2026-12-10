import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Integral retractions of pairs of full-rank lattices

Application to the ungraded Chern character realization question in Notes.md.
-/

/-!
# Integral splitting along a distinguished vector

An integer lattice on which a rational linear functional takes integral values
splits along any lattice vector sent to one. Such a vector is primitive with
respect to integer divisibility in every lattice on which the functional is integral.
-/

namespace ChernLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The functional takes integer values on the lattice. -/
def IntegralOn (r : V →ₗ[ℚ] ℚ) (M : Submodule ℤ V) : Prop :=
  ∀ v ∈ M, ∃ z : ℤ, r v = (z : ℚ)

/-- Every lattice vector has a unique coefficient of the distinguished vector
such that subtracting the corresponding multiple leaves a vector in the kernel.
The remainder is determined by the vector and that coefficient. -/
theorem existsUnique_int_sub_mem_ker {r : V →ₗ[ℚ] ℚ} {M : Submodule ℤ V} {e v : V}
    (he : e ∈ M) (hr : r e = 1) (hM : IntegralOn r M) (hv : v ∈ M) :
    ∃! z : ℤ, v - z • e ∈ M ∧ r (v - z • e) = 0 := by
  obtain ⟨z, hz⟩ := hM v hv
  have hrem (a : ℤ) : r (v - a • e) = r v - (a : ℚ) := by
    rw [map_sub, map_zsmul, hr, zsmul_one]
  refine ⟨z, ⟨M.sub_mem hv (M.smul_mem z he), ?_⟩, ?_⟩
  · rw [hrem, hz, sub_self]
  · intro a ha
    apply Int.cast_injective (α := ℚ)
    exact ((sub_eq_zero.mp ((hrem a).symm.trans ha.2)).symm.trans hz)

/-- If a vector of a lattice with integral functional values has an integer
multiple sent to one, then the integer multiplier is a unit. -/
theorem multiplier_eq_one_or_neg_one {r : V →ₗ[ℚ] ℚ} {K : Submodule ℤ V}
    {e w : V} {d : ℤ} (hr : r e = 1) (hK : IntegralOn r K)
    (hw : w ∈ K) (hmul : d • w = e) : d = 1 ∨ d = -1 := by
  obtain ⟨z, hz⟩ := hK w hw
  have hq : ((d : ℚ) * (z : ℚ)) = 1 := by
    calc
      (d : ℚ) * (z : ℚ) = r (d • w) := by rw [map_zsmul, hz, zsmul_eq_mul]
      _ = 1 := (congrArg r hmul).trans hr
  have hi : d * z = 1 := by
    apply Int.cast_injective (α := ℚ)
    simpa only [Int.cast_mul, Int.cast_one] using hq
  exact Int.eq_one_or_neg_one_of_mul_eq_one hi

/-- If the distinguished vector belongs to `H`, scaling `K` by an integer
at least two cannot even produce a lattice containing `H`. -/
theorem not_le_map_int_smul {r : V →ₗ[ℚ] ℚ} {H K : Submodule ℤ V} {e : V} {d : ℤ}
    (he : e ∈ H) (hr : r e = 1) (hK : IntegralOn r K) (hd : 2 ≤ d) :
    ¬ H ≤ K.map (d • (LinearMap.id : V →ₗ[ℤ] V)) := by
  intro hle
  obtain ⟨w, hw, hmul⟩ := Submodule.mem_map.mp (hle he)
  have hdunit := multiplier_eq_one_or_neg_one hr hK hw (by simpa using hmul)
  omega

/-- In particular, the two lattices cannot differ by an integer scaling of
factor at least two. -/
theorem ne_map_int_smul {r : V →ₗ[ℚ] ℚ} {H K : Submodule ℤ V} {e : V} {d : ℤ}
    (he : e ∈ H) (hr : r e = 1) (hK : IntegralOn r K) (hd : 2 ≤ d) :
    H ≠ K.map (d • (LinearMap.id : V →ₗ[ℤ] V)) :=
  fun h => not_le_map_int_smul he hr hK hd h.le

end ChernLattice

namespace ChernLattice

variable {V H K : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup H] [Module ℤ H] [AddCommGroup K] [Module ℤ K]

/-- The images of two comparison maps split along the common unit when both
comparison maps commute with restriction to a point. Torsion is already
invisible in a rational vector space. -/
theorem split_comparison_images
    (h : H →ₗ[ℤ] V) (k : K →ₗ[ℤ] V) (r : V →ₗ[ℚ] ℚ)
    (rh : H →+ ℤ) (rk : K →+ ℤ) (oneH : H) (oneK : K)
    (hpoint : ∀ x, r (h x) = (rh x : ℚ)) (kpoint : ∀ x, r (k x) = (rk x : ℚ))
    (hunit : h oneH = k oneK) (hrank : rh oneH = 1) :
    ∃ e ∈ LinearMap.range h, e ∈ LinearMap.range k ∧ r e = 1 ∧
      IntegralOn r (LinearMap.range h) ∧ IntegralOn r (LinearMap.range k) ∧
      ∀ M ∈ ({LinearMap.range h, LinearMap.range k} : Set (Submodule ℤ V)), ∀ v ∈ M,
        ∃! z : ℤ, v - z • e ∈ M ∧ r (v - z • e) = 0 := by
  have hu : r (h oneH) = 1 := by rw [hpoint,hrank,Int.cast_one]
  have ih : IntegralOn r (LinearMap.range h) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨rh x,hpoint x⟩
  have ik : IntegralOn r (LinearMap.range k) := by
    rintro _ ⟨x,rfl⟩
    exact ⟨rk x,kpoint x⟩
  have eh : h oneH ∈ LinearMap.range h := ⟨_,rfl⟩
  have ek : h oneH ∈ LinearMap.range k := ⟨_,hunit.symm⟩
  refine ⟨h oneH,eh,ek,hu,ih,ik,?_⟩
  intro M hM v hv
  rcases hM with rfl | hM
  · exact existsUnique_int_sub_mem_ker eh hu ih hv
  · obtain rfl : M = LinearMap.range k := hM
    exact existsUnique_int_sub_mem_ker ek hu ik hv

/-- Coordinates of a rational linear functional in the standard basis. -/
theorem linear_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : (ι → ℚ) →ₗ[ℚ] ℚ) (x : ι → ℚ) :
    r x = ∑ i, r (Pi.single i 1) * x i := by
  calc
    r x = r (∑ i, Pi.single i (x i)) := congrArg r (Finset.univ_sum_single x).symm
    _ = ∑ i, r (Pi.single i (x i)) := map_sum r _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hvec : Pi.single i (x i) = x i • (Pi.single i 1 : ι → ℚ) := by
        ext j
        by_cases h : j = i
        · subst j; simp
        · simp [Pi.single_eq_of_ne h, Pi.smul_apply]
      rw [hvec,map_smul]
      simp [mul_comm]

end ChernLattice

namespace ChernLattice

/-- In rational dimension one the unit and augmentation determine the
integral lattice completely. -/
theorem rank_one_lattice {V : Type*} [AddCommGroup V] [Module ℚ V]
    (hV : Module.finrank ℚ V = 1) (M : Submodule ℤ V) (r : V →ₗ[ℚ] ℚ) {e : V}
    (he : e ∈ M) (hunit : r e = 1) (hint : IntegralOn r M) :
    ∀ v : V, v ∈ M ↔ ∃ z : ℤ, v = z • e := by
  intro v
  constructor
  · intro hv
    have hne : e ≠ 0 := by intro h; simp [h] at hunit
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one hV hne v
    obtain ⟨z,hz⟩ := hint v hv
    have hcoef : c = (z:ℚ) := by simpa [← hc,hunit] using hz
    exact ⟨z,by rw [← hc,hcoef,Int.cast_smul_eq_zsmul]⟩
  · rintro ⟨z,rfl⟩
    exact M.smul_mem z he

end ChernLattice

open scoped BigOperators

namespace DiagonalLattice

variable {ι : Type*}

/-- Rational vectors obtained by scaling the integer coordinates by `d`. -/
def diagonalLattice (d : ι → ℚ) : Set (ι → ℚ) :=
  {x | ∃ z : ι → ℤ, ∀ i, x i = d i * (z i : ℚ)}

/-- The dot product with `y` takes integer values on `s`. -/
def dotIntegralOn [Fintype ι] (s : Set (ι → ℚ)) (y : ι → ℚ) : Prop :=
  ∀ x ∈ s, ∃ z : ℤ, (∑ i, y i * x i) = (z : ℚ)

/-- Testing scaled coordinate vectors detects every integral dot product. -/
theorem dotIntegralOn_diagonal_iff [Fintype ι] (d y : ι → ℚ) :
    dotIntegralOn (diagonalLattice d) y ↔
      ∃ w : ι → ℤ, ∀ i, y i * d i = (w i : ℚ) := by
  classical
  constructor
  · intro hy
    suffices h : ∀ i, ∃ m : ℤ, y i * d i = (m : ℚ) by
      choose w hw using h
      exact ⟨w, hw⟩
    intro i
    let z : ι → ℤ := fun j => if j = i then 1 else 0
    obtain ⟨m, hm⟩ := hy (fun j => d j * (z j : ℚ)) ⟨z, fun _ => rfl⟩
    refine ⟨m, ?_⟩
    change (∑ j, y j * (d j * (z j : ℚ))) = (m : ℚ) at hm
    rw [Finset.sum_eq_single i] at hm
    · simpa [z] using hm
    · intro j _ hji
      simp [z, hji]
    · simp
  · rintro ⟨w, hw⟩ x ⟨z, hz⟩
    refine ⟨∑ i, w i * z i, ?_⟩
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [hz i, ← mul_assoc, hw i]

private theorem exists_mul_of_cross_mul {a b : ℕ} (hab : Nat.Coprime a b)
    {m n : ℤ} (h : (b : ℚ) * (m : ℚ) = (a : ℚ) * (n : ℚ)) :
    ∃ z : ℤ, (m : ℚ) = (a : ℚ) * (z : ℚ) := by
  have hc : IsCoprime (a : ℤ) (b : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime]
    simpa using hab
  obtain ⟨s, t, hst⟩ := hc
  have hbezout : (s : ℚ) * (a : ℚ) + (t : ℚ) * (b : ℚ) = 1 := by
    exact_mod_cast hst
  refine ⟨s * m + t * n, ?_⟩
  push_cast
  calc
    (m : ℚ) = ((s : ℚ) * (a : ℚ) + (t : ℚ) * (b : ℚ)) * (m : ℚ) := by
      rw [hbezout, one_mul]
    _ = (a : ℚ) * ((s : ℚ) * (m : ℚ) + (t : ℚ) * (n : ℚ)) := by
      linear_combination (t : ℚ) * h

/-- The intersection of the integer lattice and the lattice scaled by reduced fractions. -/
theorem mem_inter_iff (a b : ι → ℕ) (hab : ∀ i, Nat.Coprime (a i) (b i))
    (hb : ∀ i, 0 < b i) (x : ι → ℚ) :
    x ∈ diagonalLattice (fun _ => 1) ∩ diagonalLattice (fun i => (a i : ℚ) / b i) ↔
      x ∈ diagonalLattice (fun i => (a i : ℚ)) := by
  have hb' (i : ι) : (b i : ℚ) ≠ 0 := by exact_mod_cast (hb i).ne'
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    suffices h : ∀ i, ∃ z : ℤ, x i = (a i : ℚ) * (z : ℚ) by
      choose z hz using h
      exact ⟨z, hz⟩
    intro i
    have hm' : x i = (m i : ℚ) := by simpa using hm i
    have hdiv : (m i : ℚ) = ((a i : ℚ) * (n i : ℚ)) / (b i : ℚ) := by
      simpa only [hm', div_mul_eq_mul_div] using hn i
    have hmul := (eq_div_iff (hb' i)).mp hdiv
    rw [hm']
    exact exists_mul_of_cross_mul (hab i) (by simpa only [mul_comm] using hmul)
  · rintro ⟨z, hz⟩
    refine ⟨⟨fun i => (a i : ℤ) * z i, ?_⟩, ⟨fun i => (b i : ℤ) * z i, ?_⟩⟩
    · intro i
      simpa using hz i
    · intro i
      rw [hz i]
      push_cast
      rw [← mul_assoc, div_mul_cancel₀ _ (hb' i)]

/-- Common integral dot products correspond to the lattice scaled by the denominators. -/
theorem dotIntegralOn_both_iff [Fintype ι] (a b : ι → ℕ)
    (hab : ∀ i, Nat.Coprime (a i) (b i)) (hb : ∀ i, 0 < b i) (y : ι → ℚ) :
    dotIntegralOn (diagonalLattice (fun _ => 1)) y ∧
      dotIntegralOn (diagonalLattice (fun i => (a i : ℚ) / b i)) y ↔
      y ∈ diagonalLattice (fun i => (b i : ℚ)) := by
  rw [dotIntegralOn_diagonal_iff, dotIntegralOn_diagonal_iff]
  have hb' (i : ι) : (b i : ℚ) ≠ 0 := by exact_mod_cast (hb i).ne'
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    suffices h : ∀ i, ∃ z : ℤ, y i = (b i : ℚ) * (z : ℚ) by
      choose z hz using h
      exact ⟨z, hz⟩
    intro i
    have hm' : y i = (m i : ℚ) := by simpa using hm i
    have hdiv : (n i : ℚ) = (y i * (a i : ℚ)) / (b i : ℚ) := by
      simpa only [mul_div_assoc] using (hn i).symm
    have hmul := (eq_div_iff (hb' i)).mp hdiv
    rw [hm'] at hmul ⊢
    exact exists_mul_of_cross_mul (hab i).symm (by simpa only [mul_comm] using hmul.symm)
  · rintro ⟨z, hz⟩
    refine ⟨⟨fun i => (b i : ℤ) * z i, ?_⟩, ⟨fun i => (a i : ℤ) * z i, ?_⟩⟩
    · intro i
      simpa using hz i
    · intro i
      rw [hz i]
      push_cast
      field_simp [hb' i]

end DiagonalLattice

namespace DiagonalLattice

variable {ι : Type*} [Fintype ι]

/-- The content of the pairing between a common lattice and its common integral dual. -/
noncomputable def pairingContent (a b : ι → ℕ) : ℤ :=
  Finset.univ.gcd fun i => (a i : ℤ)*(b i : ℤ)

/-- Every multiple of the content is obtained using the same first vector
(u is identically one). Thus these are actual values, not only their ideal span. -/
theorem pairing_represented_iff (a b : ι → ℕ) (t : ℤ) :
    (∃ u v : ι → ℤ, (∑ i, ((a i : ℤ)*u i)*((b i : ℤ)*v i)) = t) ↔
      pairingContent a b ∣ t := by
  classical
  let D : ι → ℤ := fun i => (a i : ℤ)*(b i : ℤ)
  constructor
  · rintro ⟨u,v,rfl⟩
    apply Finset.dvd_sum
    intro i _
    have hi : pairingContent a b ∣ D i := Finset.gcd_dvd (Finset.mem_univ i)
    convert dvd_mul_of_dvd_left hi (u i * v i) using 1
    dsimp [D]
    ring
  · rintro ⟨k,hk⟩
    obtain ⟨w,hw⟩ := Finset.univ.gcd_eq_sum_mul D
    refine ⟨fun _ => 1,fun i => w i*k,?_⟩
    rw [hk]
    change _ = (Finset.univ.gcd D)*k
    rw [hw, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [D]
    ring

end DiagonalLattice

namespace DiagonalLattice

variable {ι : Type*} [Fintype ι]

/-- Integral values of common integral functionals on common vectors. -/
def represents (H K : Set (ι → ℚ)) (t : ℤ) : Prop :=
  ∃ x ∈ H ∩ K, ∃ y : ι → ℚ, dotIntegralOn H y ∧ dotIntegralOn K y ∧
    (∑ i, y i * x i) = (t : ℚ)

/-- In simultaneous diagonal coordinates the image of the pairing is the
principal ideal generated by the gcd of the numerator-denominator products. -/
theorem represents_iff_content_dvd (a b : ι → ℕ) (hab : ∀ i, Nat.Coprime (a i) (b i))
    (hb : ∀ i, 0 < b i) (t : ℤ) :
    represents (diagonalLattice (fun _ => 1)) (diagonalLattice (fun i => (a i:ℚ)/b i)) t ↔
      pairingContent a b ∣ t := by
  rw [← pairing_represented_iff]
  constructor
  · rintro ⟨x,hx,y,hyH,hyK,ht⟩
    obtain ⟨u,hu⟩ := (mem_inter_iff a b hab hb x).1 hx
    obtain ⟨v,hv⟩ := (dotIntegralOn_both_iff a b hab hb y).1 ⟨hyH,hyK⟩
    refine ⟨u,v,?_⟩
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← ht]
    apply Finset.sum_congr rfl
    intro i _
    rw [hu i,hv i]
    ring
  · rintro ⟨u,v,ht⟩
    let x (i : ι) : ℚ := (a i:ℚ)*u i
    let y (i : ι) : ℚ := (b i:ℚ)*v i
    have hx := (mem_inter_iff a b hab hb x).2 ⟨u,fun _ => rfl⟩
    obtain ⟨hyH,hyK⟩ := (dotIntegralOn_both_iff a b hab hb y).2 ⟨v,fun _ => rfl⟩
    refine ⟨x,hx,y,hyH,hyK,?_⟩
    rw [← ht]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    dsimp [x,y]
    ring

/-- An actual rational retraction of both integral lattices supplies the value one. -/
theorem represents_one_of_retraction {H K : Set (ι → ℚ)} {e : ι → ℚ}
    (r : (ι → ℚ) →ₗ[ℚ] ℚ) (he : e ∈ H ∩ K) (hre : r e = 1)
    (hH : ∀ x ∈ H, ∃ n : ℤ, r x = (n:ℚ)) (hK : ∀ x ∈ K, ∃ n : ℤ, r x = (n:ℚ)) :
    represents H K 1 := by
  classical
  let y (i : ι) := r (Pi.single i 1)
  have hdot (x : ι → ℚ) : r x = ∑ i, y i*x i := ChernLattice.linear_eq_dot r x
  refine ⟨e,he,y,?_,?_,?_⟩
  · intro x hx
    simpa only [← hdot] using hH x hx
  · intro x hx
    simpa only [← hdot] using hK x hx
  · simpa only [← hdot,Int.cast_one] using hre

/-- A common integral point and a common integral rational functional of
pairing one are precisely a simultaneous split unit in the two lattices. -/
theorem common_retraction_iff (H K : Set (ι → ℚ)) :
    (∃ e ∈ H ∩ K, ∃ r : (ι → ℚ) →ₗ[ℚ] ℚ, r e = 1 ∧
      (∀ x ∈ H, ∃ n : ℤ, r x = (n:ℚ)) ∧ (∀ x ∈ K, ∃ n : ℤ, r x = (n:ℚ))) ↔
    represents H K 1 := by
  constructor
  · rintro ⟨e,he,r,hr,hH,hK⟩
    exact represents_one_of_retraction r he hr hH hK
  · rintro ⟨e,he,y,hH,hK,hval⟩
    let r : (ι → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun x => ∑ i, y i*x i
        map_add' := by intro x z; simp [mul_add,Finset.sum_add_distrib]
        map_smul' := by
          intro c x
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring }
    refine ⟨e,he,r,?_,hH,hK⟩
    change (∑ i, y i*e i) = 1
    simpa only [Int.cast_one] using hval

end DiagonalLattice

namespace DiagonalLattice

/-- The pair in rank two has slopes d and 1/d. Its relative determinant is one. -/
def num (d : ℕ) : Bool → ℕ := fun i => if i then 1 else d
def den (d : ℕ) : Bool → ℕ := fun i => if i then d else 1
def slopes (d : ℕ) (i : Bool) : ℚ := (num d i : ℚ)/den d i

theorem reciprocal_slopes (d : ℕ) (hd : 0 < d) : slopes d false * slopes d true = 1 := by
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [slopes,num,den,hdq]

/-- Both common-denominator inclusions hold for the same multiplier. -/
theorem two_sided_clear (d : ℕ) (hd : 0 < d) :
    (∀ x ∈ diagonalLattice (slopes d), (d:ℚ) • x ∈ diagonalLattice (fun _ => 1)) ∧
    (∀ x ∈ diagonalLattice (fun _ : Bool => 1), (d:ℚ) • x ∈ diagonalLattice (slopes d)) := by
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · rintro x ⟨z,hz⟩
    refine ⟨fun i => if i then z i else (d:ℤ)^2*z i,?_⟩
    intro i
    cases i <;> simp [Pi.smul_apply,smul_eq_mul,hz,slopes,num,den,hdq]
    ring
  · rintro x ⟨z,hz⟩
    refine ⟨fun i => if i then (d:ℤ)^2*z i else z i,?_⟩
    intro i
    cases i <;> simp [Pi.smul_apply,smul_eq_mul,hz,slopes,num,den]
    field_simp [hdq]

/-- Despite the matching determinant and two-sided denominator bound, the
unit cannot split off from both lattices for any d greater than one. -/
theorem reciprocal_pair_obstructed (d : ℕ) (hd : 2 ≤ d) :
    ¬ represents (diagonalLattice (fun _ => 1)) (diagonalLattice (slopes d)) 1 := by
  have hp (i : Bool) : Nat.Coprime (num d i) (den d i) := by cases i <;> simp [num,den]
  have hb (i : Bool) : 0 < den d i := by cases i <;> simp [den]; omega
  intro h
  have h1 := (represents_iff_content_dvd (num d) (den d) hp hb 1).mp h
  have hdiv : (d:ℤ) ∣ pairingContent (num d) (den d) := by
    apply Finset.dvd_gcd
    intro i _
    cases i <;> simp [num,den]
  obtain ⟨z,hz⟩ := hdiv.trans h1
  have hone := Int.eq_one_or_neg_one_of_mul_eq_one hz.symm
  omega

end DiagonalLattice

open scoped Finset

namespace DiagonalLattice

/-- A diagonal integer matrix that factors the identity has at least `k` diagonal
entries nonzero modulo every prime. -/
theorem le_card_not_dvd_of_mul_diagonal_mul_eq_one
    {k n : ℕ} (U : Matrix (Fin k) (Fin n) ℤ) (d : Fin n → ℤ)
    (V : Matrix (Fin n) (Fin k) ℤ) (h : U * Matrix.diagonal d * V = 1)
    (l : ℕ) (hl : l.Prime) :
    k ≤ #{i | ¬ (l : ℤ) ∣ d i} := by
  have : Fact l.Prime := ⟨hl⟩
  let f : ℤ →+* ZMod l := Int.castRingHom (ZMod l)
  let w : Fin n → ZMod l := fun i => f (d i)
  have hmod : U.map f * Matrix.diagonal w * V.map f = 1 := by
    simpa only [Matrix.map_mul, Matrix.diagonal_map (map_zero f),
      Matrix.map_one f (map_zero f) (map_one f)] using
      congrArg (fun M : Matrix (Fin k) (Fin k) ℤ => M.map f) h
  calc
    k = (U.map f * Matrix.diagonal w * V.map f).rank := by
      rw [hmod, Matrix.rank_one, Fintype.card_fin]
    _ ≤ (U.map f * Matrix.diagonal w).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (Matrix.diagonal w).rank := Matrix.rank_mul_le_right _ _
    _ = #{i | ¬ (l : ℤ) ∣ d i} := by
      rw [Matrix.rank_diagonal, Fintype.card_subtype]
      change #{i : Fin n | ¬ (d i : ZMod l) = 0} = _
      simp only [ZMod.intCast_zmod_eq_zero_iff_dvd]

end DiagonalLattice

namespace DiagonalLattice

/-- Each coordinate direction lost at a prime limits how many common integral
units can be separated by integer-valued functionals. -/
theorem common_axes_bound {k n : ℕ} (a b : Fin n → ℕ)
    (hab : ∀ i, Nat.Coprime (a i) (b i)) (hb : ∀ i, 0 < b i)
    (x y : Fin k → Fin n → ℚ)
    (hx : ∀ j, x j ∈ diagonalLattice (fun _ => 1) ∩ diagonalLattice (fun i => (a i:ℚ)/b i))
    (hy : ∀ j, dotIntegralOn (diagonalLattice (fun _ => 1)) (y j) ∧
      dotIntegralOn (diagonalLattice (fun i => (a i:ℚ)/b i)) (y j))
    (hpair : ∀ j t, (∑ i, y j i*x t i) = if j=t then 1 else 0)
    (l : ℕ) (hl : l.Prime) :
    k ≤ ((Finset.univ : Finset (Fin n)).filter fun i => ¬ (l:ℤ) ∣ (a i:ℤ)*(b i:ℤ)).card := by
  classical
  choose v hv using fun j => (mem_inter_iff a b hab hb (x j)).1 (hx j)
  choose u hu using fun j => (dotIntegralOn_both_iff a b hab hb (y j)).1 (hy j)
  let U : Matrix (Fin k) (Fin n) ℤ := fun j i => u j i
  let V : Matrix (Fin n) (Fin k) ℤ := fun i t => v t i
  let d (i : Fin n) : ℤ := (a i:ℤ)*(b i:ℤ)
  apply le_card_not_dvd_of_mul_diagonal_mul_eq_one U d V _ l hl
  ext j t
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.mul_diagonal]
  apply Int.cast_injective (α := ℚ)
  push_cast
  calc
    _ = ∑ i, y j i*x t i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hu j i,hv t i]
      simp [U,V,d]
      ring
    _ = _ := by simpa using hpair j t

end DiagonalLattice

#print axioms ChernLattice.split_comparison_images
#print axioms ChernLattice.existsUnique_int_sub_mem_ker
#print axioms ChernLattice.rank_one_lattice
#print axioms DiagonalLattice.mem_inter_iff
#print axioms DiagonalLattice.dotIntegralOn_both_iff
#print axioms DiagonalLattice.represents_iff_content_dvd
#print axioms DiagonalLattice.common_retraction_iff
#print axioms DiagonalLattice.reciprocal_slopes
#print axioms DiagonalLattice.two_sided_clear
#print axioms DiagonalLattice.reciprocal_pair_obstructed
#print axioms DiagonalLattice.common_axes_bound
