import AxisMedian
import ImbalanceMap

/-! Transfer two axis medians to rays based at an arbitrary point and allow outliers. -/
namespace TwoRay
open Finset ImbalanceMap Green75

private theorem ray_image (p : ℝ × ℝ) (a : ℝ) (F : Finset (ℝ × ℝ))
    (hf : ∀ x ∈ F, x.2 = p.2 + a*(x.1-p.1)) :
    (F.image (fun x => x.1-p.1)).image (fun t => (p.1+t,p.2+a*t)) = F := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have he : (p.1+(x.1-p.1),p.2+a*(x.1-p.1)) = x := by
      apply Prod.ext
      · dsimp; ring
      · exact (hf x hx).symm
    exact he.symm ▸ hx
  · intro hz
    refine mem_image.mpr ⟨z.1-p.1, mem_image_of_mem _ hz, ?_⟩
    apply Prod.ext
    · dsimp; ring
    · exact (hf z hz).symm

theorem exists_line (X F G : Finset (ℝ × ℝ)) (p : ℝ × ℝ) (a b : ℝ)
    (hab : a < b) (hF : F.Nonempty) (hG : G.Nonempty) (hFX : F ⊆ X) (hGX : G ⊆ X)
    (hf : ∀ x ∈ F, p.1 < x.1 ∧ x.2 = p.2 + a*(x.1-p.1))
    (hg : ∀ x ∈ G, p.1 < x.1 ∧ x.2 = p.2 + b*(x.1-p.1)) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧
      imbalance X u v ≤ 1 + ((X \ (F ∪ G)).card : ℤ) := by
  classical
  let S := F.image (fun x => x.1-p.1)
  let T := G.image (fun x => x.1-p.1)
  let f := affine p (1,a) (1,b)
  have hd : (1:ℝ)*b-a*1 ≠ 0 := by linarith
  have hs : ∀ x ∈ S, 0 < x := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact sub_pos.mpr (hf q hq).1
  have ht : ∀ x ∈ T, 0 < x := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact sub_pos.mpr (hg q hq).1
  obtain ⟨s,hs',t,ht',hne,hbal⟩ := exists_median_line_two_positive_axes S T
    (hF.image _) (hG.image _) hs ht
  let A := S.map horizontalAxisEmbedding ∪ T.map verticalAxisEmbedding
  have hfa : A.image f = F ∪ G := by
    change (S.map horizontalAxisEmbedding ∪ T.map verticalAxisEmbedding).image f = _
    rw [image_union]
    congr 1
    · rw [map_eq_image, image_image]
      change S.image (fun t => (p.1+1*t+1*0,p.2+a*t+b*0)) = F
      simpa only [one_mul, mul_zero, add_zero] using ray_image p a F (fun x hx => (hf x hx).2)
    · rw [map_eq_image, image_image]
      change T.image (fun t => (p.1+1*0+1*t,p.2+a*0+b*t)) = G
      simpa only [one_mul, mul_zero, add_zero] using ray_image p b G (fun x hx => (hg x hx).2)
  have hsub : A.image f ⊆ X := hfa ▸ union_subset hFX hGX
  have hm₁ : (s,0) ∈ A := mem_union_left _ (mem_map.mpr ⟨s,hs',rfl⟩)
  have hm₂ : (0,t) ∈ A := mem_union_right _ (mem_map.mpr ⟨t,ht',rfl⟩)
  refine ⟨f (s,0), hsub (mem_image_of_mem _ hm₁), f (0,t), hsub (mem_image_of_mem _ hm₂),
    fun h => hne (affine_injective p (1,a) (1,b) hd h), ?_⟩
  have h := imbalance_le_imbalance_add_card_sdiff hsub (f (s,0)) (f (0,t))
  have he := imbalance_image_affine p (1,a) (1,b) hd A (s,0) (0,t)
  change imbalance (A.image f) (f (s,0)) (f (0,t)) = imbalance A (s,0) (0,t) at he
  rw [he,hfa] at h
  exact h.trans (add_le_add hbal (le_refl _))

end TwoRay
#print axioms TwoRay.exists_line