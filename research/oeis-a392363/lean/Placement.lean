import IamondRigid

namespace OMA.S_oeis_a392363

def unroot (z p : ℤ × ℤ) : ℤ × ℤ :=
  if (z.1+z.2)%2=0 then (p.1+z.1,p.2+z.2) else (z.1-p.1,z.2-p.2)

def unrootIso (z : ℤ × ℤ) : G ≃g G where
  toFun := unroot z
  invFun p := if (z.1+z.2)%2=0 then (p.1-z.1,p.2-z.2) else (z.1-p.1,z.2-p.2)
  left_inv := by rintro ⟨a,b⟩; simp only [unroot]; split <;> simp_all
  right_inv := by rintro ⟨a,b⟩; simp only [unroot]; split <;> simp_all
  map_rel_iff' := by
    rcases z with ⟨a,b⟩
    rintro ⟨x,y⟩ ⟨u,v⟩
    change G.Adj (unroot (a,b) (x,y)) (unroot (a,b) (u,v)) ↔ G.Adj (x,y) (u,v)
    by_cases h : (a+b)%2=0 <;>
      simp only [unroot,h,if_true,if_false,G,SimpleGraph.fromRel_adj,ne_eq,
        Prod.mk.injEq,even_iff_two_dvd,Prod.fst,Prod.snd] <;> omega

theorem unroot_origin (z : ℤ × ℤ) : unrootIso z (0,0) = z := by
  rcases z with ⟨a,b⟩
  change unroot _ _ = _
  simp [unroot]

def fits (P S : List (ℤ × ℤ)) : Bool :=
  S.any fun z => rootedOrientations.any fun g =>
    P.all fun p => decide (unroot z (g p) ∈ S)

theorem fits_iff (P S : List (ℤ × ℤ)) (root : (0,0) ∈ P) :
    fits P S = true ↔ ∃ f : G ≃g G, ∀ p ∈ P, f p ∈ S := by
  simp only [fits,List.any_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨z,_,g,_,hg⟩
    exact ⟨g.trans (unrootIso z),hg⟩
  · rintro ⟨f,hf⟩
    let z := f (0,0)
    let e := unrootIso z
    let g := f.trans e.symm
    have hg : g (0,0) = (0,0) := by
      change e.symm z = _
      apply e.toEquiv.injective
      exact (e.toEquiv.apply_symm_apply z).trans (unroot_origin z).symm
    refine ⟨z,hf _ root,g,rooted_orientations_complete g hg,?_⟩
    intro p hp
    change e.toEquiv (e.toEquiv.symm (f p)) ∈ S
    rw [e.toEquiv.apply_symm_apply]
    exact hf p hp

end OMA.S_oeis_a392363
#print axioms OMA.S_oeis_a392363.fits_iff
