import Mathlib

/-! Shear a finite configuration so that every first coordinate is distinct. -/
namespace AngleShear
open Finset

def shear (r : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1+r*x.2,x.2)

theorem injective (r : ℝ) : Function.Injective (shear r) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change (a+r*b,b) = (c+r*d,d) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  subst d
  exact Prod.ext (by dsimp; linarith) rfl

theorem exists_separating (X : Finset (ℝ × ℝ)) :
    ∃ r : ℝ, Set.InjOn Prod.fst (↑(X.image (shear r)) : Set (ℝ × ℝ)) := by
  classical
  let bad := (X ×ˢ X).image (fun z => -(z.1.1-z.2.1)/(z.1.2-z.2.2))
  obtain ⟨r,hr⟩ := bad.exists_notMem
  refine ⟨r,?_⟩
  intro x hx y hy he
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  change u.1+r*u.2 = v.1+r*v.2 at he
  by_cases h₂ : u.2 = v.2
  · exact Prod.ext he h₂
  exfalso
  apply hr
  refine mem_image.mpr ⟨(u,v), mem_product.mpr ⟨hu,hv⟩, ?_⟩
  change -(u.1-v.1)/(u.2-v.2) = r
  apply (div_eq_iff (sub_ne_zero.mpr h₂)).mpr
  linarith

theorem exists_pivot (X : Finset (ℝ × ℝ)) (hn : X.Nonempty) :
    ∃ (r : ℝ) (p : ℝ × ℝ), p ∈ X.image (shear r) ∧
      ∀ x ∈ (X.image (shear r)).erase p, p.1 < x.1 := by
  classical
  obtain ⟨r,hr⟩ := exists_separating X
  obtain ⟨p,hp,hle⟩ := (X.image (shear r)).exists_min_image Prod.fst (hn.image _)
  refine ⟨r,p,hp,?_⟩
  intro x hx
  obtain ⟨hne,hm⟩ := mem_erase.mp hx
  exact lt_of_le_of_ne (hle x hm) (fun h => hne (hr hp hm h).symm)

end AngleShear
#print axioms AngleShear.exists_pivot