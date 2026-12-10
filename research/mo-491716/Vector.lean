import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

namespace OMA.BellProjective

/-- Coefficients in increasing degree for the quotient by `X^17 - X - 1`. -/
structure ArtinVector where
  c0 : ZMod 17
  c1 : ZMod 17
  c2 : ZMod 17
  c3 : ZMod 17
  c4 : ZMod 17
  c5 : ZMod 17
  c6 : ZMod 17
  c7 : ZMod 17
  c8 : ZMod 17
  c9 : ZMod 17
  c10 : ZMod 17
  c11 : ZMod 17
  c12 : ZMod 17
  c13 : ZMod 17
  c14 : ZMod 17
  c15 : ZMod 17
  c16 : ZMod 17
  deriving DecidableEq

namespace ArtinVector

def one : ArtinVector := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Multiply by `X + C a`, sending the degree-17 term to degrees zero and one. -/
def step (a : ZMod 17) (v : ArtinVector) : ArtinVector :=
  ⟨a * v.c0 + v.c16, a * v.c1 + v.c0 + v.c16,
   a * v.c2 + v.c1,
   a * v.c3 + v.c2,
   a * v.c4 + v.c3,
   a * v.c5 + v.c4,
   a * v.c6 + v.c5,
   a * v.c7 + v.c6,
   a * v.c8 + v.c7,
   a * v.c9 + v.c8,
   a * v.c10 + v.c9,
   a * v.c11 + v.c10,
   a * v.c12 + v.c11,
   a * v.c13 + v.c12,
   a * v.c14 + v.c13,
   a * v.c15 + v.c14,
   a * v.c16 + v.c15⟩

noncomputable def poly (v : ArtinVector) : (ZMod 17)[X] :=
  C v.c0 + C v.c1 * X^1 + C v.c2 * X^2 + C v.c3 * X^3 +
  C v.c4 * X^4 + C v.c5 * X^5 + C v.c6 * X^6 + C v.c7 * X^7 +
  C v.c8 * X^8 + C v.c9 * X^9 + C v.c10 * X^10 + C v.c11 * X^11 +
  C v.c12 * X^12 + C v.c13 * X^13 + C v.c14 * X^14 + C v.c15 * X^15 +
  C v.c16 * X^16

private theorem poly_one : one.poly = 1 := by
  simp [poly, one]

private theorem step_difference (a : ZMod 17) (v : ArtinVector) :
    (X + C a) * v.poly - (step a v).poly = (X^17 - X - 1) * C v.c16 := by
  simp only [poly, step, map_add, map_mul]
  ring

private theorem degree_bound (v : ArtinVector) : v.poly.degree ≤ 16 := by
  unfold poly
  compute_degree

private theorem poly_injective : Function.Injective poly := by
  intro v w h
  cases v
  cases w
  congr 1
  · have h0 := congrArg (fun q : (ZMod 17)[X] => q.coeff 0) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h0
  · have h1 := congrArg (fun q : (ZMod 17)[X] => q.coeff 1) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h1
  · have h2 := congrArg (fun q : (ZMod 17)[X] => q.coeff 2) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h2
  · have h3 := congrArg (fun q : (ZMod 17)[X] => q.coeff 3) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h3
  · have h4 := congrArg (fun q : (ZMod 17)[X] => q.coeff 4) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h4
  · have h5 := congrArg (fun q : (ZMod 17)[X] => q.coeff 5) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h5
  · have h6 := congrArg (fun q : (ZMod 17)[X] => q.coeff 6) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h6
  · have h7 := congrArg (fun q : (ZMod 17)[X] => q.coeff 7) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h7
  · have h8 := congrArg (fun q : (ZMod 17)[X] => q.coeff 8) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h8
  · have h9 := congrArg (fun q : (ZMod 17)[X] => q.coeff 9) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h9
  · have h10 := congrArg (fun q : (ZMod 17)[X] => q.coeff 10) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h10
  · have h11 := congrArg (fun q : (ZMod 17)[X] => q.coeff 11) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h11
  · have h12 := congrArg (fun q : (ZMod 17)[X] => q.coeff 12) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h12
  · have h13 := congrArg (fun q : (ZMod 17)[X] => q.coeff 13) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h13
  · have h14 := congrArg (fun q : (ZMod 17)[X] => q.coeff 14) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h14
  · have h15 := congrArg (fun q : (ZMod 17)[X] => q.coeff 15) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h15
  · have h16 := congrArg (fun q : (ZMod 17)[X] => q.coeff 16) h
    simpa [poly, coeff_add, coeff_C, coeff_C_mul_X_pow] using h16

end ArtinVector

def artinVector (xs : List ℕ) : ArtinVector :=
  xs.foldr (fun x v => ArtinVector.step x v) ArtinVector.one

noncomputable def artinFactorProd (xs : List ℕ) : (ZMod 17)[X] :=
  (xs.map (fun x => X + C (x : ZMod 17))).prod

theorem artinVector_remainder (xs : List ℕ) :
    (X^17 - X - 1 : (ZMod 17)[X]) ∣ artinFactorProd xs - (artinVector xs).poly := by
  induction xs with
  | nil => simp [artinFactorProd, artinVector, ArtinVector.poly_one]
  | cons a xs ih =>
    change _ ∣ (X + C (a : ZMod 17)) * artinFactorProd xs -
      (ArtinVector.step a (artinVector xs)).poly
    have h := dvd_mul_of_dvd_right ih (X + C (a : ZMod 17))
    have step : (X^17 - X - 1 : (ZMod 17)[X]) ∣
        (X + C (a : ZMod 17)) * (artinVector xs).poly -
          (ArtinVector.step a (artinVector xs)).poly := by
      rw [ArtinVector.step_difference]
      exact dvd_mul_right _ _
    rw [mul_sub] at h
    convert dvd_add h step using 1
    ring

theorem artin_not_dvd_of_vector_ne (xs ys : List ℕ) (hne : artinVector xs ≠ artinVector ys) :
    ¬ (X^17 - X - 1 : (ZMod 17)[X]) ∣ artinFactorProd xs - artinFactorProd ys := by
  intro hd
  let p := (artinVector xs).poly - (artinVector ys).poly
  have hp : (X^17 - X - 1 : (ZMod 17)[X]) ∣ p := by
    convert dvd_add (dvd_sub hd (artinVector_remainder xs)) (artinVector_remainder ys) using 1
    dsimp [p]
    ring
  have hp0 : p ≠ 0 := sub_ne_zero.mpr (fun h => hne (ArtinVector.poly_injective h))
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hlow := degree_le_of_dvd hp hp0
  have hhigh : p.degree ≤ 16 :=
    (degree_sub_le _ _).trans (max_le (ArtinVector.degree_bound _) (ArtinVector.degree_bound _))
  have h17 : (X^17 - X - 1 : (ZMod 17)[X]).degree = 17 := by
    compute_degree!
  rw [h17] at hlow
  exact (by norm_num : ¬ ((17 : WithBot ℕ) ≤ 16)) (hlow.trans hhigh)

end OMA.BellProjective

