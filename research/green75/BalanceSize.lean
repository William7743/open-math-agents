import AngleShear
import SlopeFibers
import TwoRay

/-! Every planar set of size at most 3K+1 spans a line of imbalance at most K. -/
namespace BalanceSize
open Finset Green75 SlopeFibers

theorem obstruction_at_pivot (X : Finset (ℝ × ℝ)) (p : ℝ × ℝ) (K : ℕ)
    (hp : p ∈ X) (hn : 2 ≤ X.card) (hfirst : ∀ x ∈ X.erase p, p.1 < x.1)
    (hbad : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → (K : ℤ) < imbalance X u v) :
    ∃ a b : ℝ, a < b ∧
      let F := (X.erase p).filter (fun x => slope p x = a)
      let G := (X.erase p).filter (fun x => slope p x = b)
      2*(K+1) ≤ (F ∪ G).card ∧ K ≤ (X \ (F ∪ G)).card := by
  classical
  obtain ⟨a,b,hab,ha,hb,hsize⟩ := exists_large_fibers X p K hp hn hfirst
    (fun q hq => hbad p hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm)
  refine ⟨a,b,hab,?_⟩
  let fiber := fun c : ℝ => (X.erase p).filter (fun x => slope p x = c)
  have hd : Disjoint (fiber a) (fiber b) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hab.ne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have hsub (c : ℝ) : fiber c ⊆ X := (filter_subset ..).trans (erase_subset ..)
  have hne (c : ℝ) (hc : c ∈ (X.erase p).image (slope p)) : (fiber c).Nonempty := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hray (c : ℝ) (x : ℝ × ℝ) (hx : x ∈ fiber c) :
      p.1 < x.1 ∧ x.2 = p.2+c*(x.1-p.1) := by
    obtain ⟨hm,hs⟩ := mem_filter.mp hx
    have hl := hfirst x hm
    have he := (div_eq_iff (ne_of_gt (sub_pos.mpr hl))).mp hs
    exact ⟨hl,by linarith⟩
  obtain ⟨u,hu,v,hv,huv,h⟩ := TwoRay.exists_line X (fiber a) (fiber b) p a b hab
    (hne a ha) (hne b hb) (hsub a) (hsub b) (hray a) (hray b)
  have hk := (hbad u hu v hv huv).trans_le h
  change 2*(K+1) ≤ (fiber a ∪ fiber b).card ∧ K ≤ (X \ (fiber a ∪ fiber b)).card
  exact ⟨(card_union_of_disjoint hd).symm ▸ hsize, by omega⟩

theorem size_of_counterexample (X : Finset (ℝ × ℝ)) (K : ℕ) (hn : 2 ≤ X.card)
    (hbad : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → (K : ℤ) < imbalance X u v) :
    3*K+2 ≤ X.card := by
  classical
  obtain ⟨r,p,hp,hfirst⟩ := AngleShear.exists_pivot X (card_pos.mp (by omega))
  let f := AngleShear.shear r
  let Y := X.image f
  have hcard : Y.card = X.card := card_image_of_injective _ (AngleShear.injective r)
  have ht (z : ℝ × ℝ) : f z = ImbalanceMap.affine (0,0) (1,0) (r,1) z := by
    simp [f,AngleShear.shear,ImbalanceMap.affine]
  have hybad (u : ℝ × ℝ) (hu : u ∈ Y) (v : ℝ × ℝ) (hv : v ∈ Y) (hne : u ≠ v) :
      (K:ℤ) < imbalance Y u v := by
    obtain ⟨u,huX,rfl⟩ := mem_image.mp hu
    obtain ⟨v,hvX,rfl⟩ := mem_image.mp hv
    have he := ImbalanceMap.imbalance_image_affine (0,0) (1,0) (r,1) (by norm_num) X u v
    have hf : f = ImbalanceMap.affine (0,0) (1,0) (r,1) := funext ht
    change (K:ℤ) < imbalance (X.image f) (f u) (f v)
    rw [hf,he]
    exact hbad u huX v hvX (fun h => hne (congrArg f h))
  obtain ⟨a,b,_,hh⟩ := obstruction_at_pivot Y p K hp (hcard ▸ hn) hfirst hybad
  dsimp only at hh
  let U := ((Y.erase p).filter fun x => slope p x = a) ∪
      ((Y.erase p).filter fun x => slope p x = b)
  have hs : U ⊆ Y := union_subset ((filter_subset ..).trans (erase_subset ..))
    ((filter_subset ..).trans (erase_subset ..))
  have he := card_sdiff_add_card_eq_card hs
  change 2*(K+1) ≤ U.card ∧ K ≤ (Y \ U).card at hh
  omega

theorem exists_line (X : Finset (ℝ × ℝ)) (K : ℕ) (hn : 2 ≤ X.card) (hs : X.card ≤ 3*K+1) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ imbalance X u v ≤ K := by
  by_contra! h
  have hh := size_of_counterexample X K hn h
  omega

theorem exists_line_floor (X : Finset (ℝ × ℝ)) (hn : 2 ≤ X.card) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ 3 * imbalance X u v ≤ (X.card:ℤ)+1 := by
  obtain ⟨u,hu,v,hv,hne,h⟩ := exists_line X ((X.card+1)/3) hn (by omega)
  exact ⟨u,hu,v,hv,hne,by omega⟩

theorem green75_through_301 (X : Finset (ℝ × ℝ)) (hn : 2 ≤ X.card) (hs : X.card ≤ 301) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ imbalance X u v ≤ 100 := exists_line X 100 hn hs

end BalanceSize
#print axioms BalanceSize.exists_line_floor
#print axioms BalanceSize.green75_through_301