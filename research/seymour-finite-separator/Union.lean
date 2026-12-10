import Labels
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Order.WellFoundedSet
import Mathlib.SetTheory.Cardinal.NatCard

namespace MinorLabels

open SimpleGraph

private abbrev ConnectedColored (k : ℕ) := {A : Colored k // A.graph.Connected}

private abbrev Components {k : ℕ} (A : Colored k) := A.graph.ConnectedComponent

private noncomputable def componentEquiv {k : ℕ} {A : Colored k} (c : Components A) :
    Fin (Nat.card c) ≃ c :=
  (Finite.equivFin c).symm

private noncomputable def component {k : ℕ} (A : Colored k)
    (c : Components A) : ConnectedColored k :=
  ⟨⟨Nat.card c, c.toSimpleGraph.comap (componentEquiv c), fun x =>
      A.label (componentEquiv c x).val⟩,
    (SimpleGraph.Iso.comap (componentEquiv c) c.toSimpleGraph).connected_iff.mpr
      c.connected_toSimpleGraph⟩

private noncomputable def componentVertex {k : ℕ} {A : Colored k} (c : Components A)
    (x : Fin (component A c).val.n) : Fin A.n :=
  (componentEquiv c x).val

private theorem componentVertex_injective {k : ℕ} {A : Colored k} (c : Components A) :
    Function.Injective (componentVertex c) :=
  Subtype.val_injective.comp (componentEquiv c).injective

private theorem componentVertex_mem {k : ℕ} {A : Colored k} (c : Components A)
    (x : Fin (component A c).val.n) : componentVertex c x ∈ c.supp :=
  (componentEquiv c x).property

private theorem connected_componentImage {k : ℕ} {A : Colored k} (c : Components A)
    (s : Set (Fin (component A c).val.n))
    (hs : ((component A c).val.graph.induce s).Connected) :
    (A.graph.induce (componentVertex c '' s)).Connected := by
  let f : (component A c).val.graph.induce s →g A.graph.induce (componentVertex c '' s) :=
    ⟨fun x => ⟨componentVertex c x, ⟨x, x.property, rfl⟩⟩, fun h => h⟩
  apply hs.map f
  rintro ⟨y, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

private noncomputable def componentIndex {k : ℕ} {A : Colored k} (c : Components A)
    (x : Fin A.n) (hx : x ∈ c.supp) : Fin (component A c).val.n :=
  (componentEquiv c).symm ⟨x, hx⟩

@[simp] private theorem componentVertex_index {k : ℕ} {A : Colored k} (c : Components A)
    (x : Fin A.n) (hx : x ∈ c.supp) : componentVertex c (componentIndex c x hx) = x :=
  congrArg Subtype.val ((componentEquiv c).apply_symm_apply ⟨x, hx⟩)

private theorem model_of_component_matching {k : ℕ} {A B : Colored k}
    (f : Components A ↪ Components B)
    (h : ∀ c, Model (component A c).val (component B (f c)).val) : Model A B := by
  classical
  choose M hconn hd hed hl using h
  let S (c : Components A) (x : Fin A.n) (hx : x ∈ c.supp) : Set (Fin B.n) :=
    componentVertex (f c) '' M c (componentIndex c x hx)
  let T (x : Fin A.n) : Set (Fin B.n) :=
    S (A.graph.connectedComponentMk x) x ConnectedComponent.connectedComponentMk_mem
  have hT (c : Components A) (x : Fin A.n) (hx : x ∈ c.supp) : T x = S c x hx := by
    have hc := (ConnectedComponent.mem_supp_iff c x).mp hx
    subst c
    rfl
  refine ⟨T, fun x => connected_componentImage _ _ (hconn _ _), ?_, ?_, ?_⟩
  · intro x y hxy
    let cx := A.graph.connectedComponentMk x
    let cy := A.graph.connectedComponentMk y
    have hx : x ∈ cx.supp := rfl
    have hy : y ∈ cy.supp := rfl
    rw [hT cx x hx, hT cy y hy]
    by_cases hcomp : cx = cy
    · have hy' : y ∈ cx.supp := hcomp.symm ▸ hy
      rw [← hT cy y hy, hT cx y hy']
      apply Set.disjoint_left.mpr
      rintro z ⟨u, hu, huz⟩ ⟨v, hv, hvz⟩
      have huv : u = v := componentVertex_injective (f cx) (huz.trans hvz.symm)
      subst v
      have hideq : componentIndex cx x hx ≠ componentIndex cx y hy' := by
        intro eq
        apply hxy
        simpa using congrArg (componentVertex cx) eq
      exact Set.disjoint_left.mp (hd cx hideq) hu hv
    · apply Set.disjoint_left.mpr
      rintro z ⟨u, _, huz⟩ ⟨v, _, hvz⟩
      have hzu : z ∈ (f cx).supp := huz ▸ componentVertex_mem (f cx) u
      have hzv : z ∈ (f cy).supp := hvz ▸ componentVertex_mem (f cy) v
      exact hcomp (f.injective (ConnectedComponent.eq_of_common_vertex hzu hzv))
  · intro x y hxy
    let c := A.graph.connectedComponentMk x
    have hx : x ∈ c.supp := rfl
    have hy : y ∈ c.supp := ConnectedComponent.connectedComponentMk_eq_of_adj hxy.symm
    rw [hT c x hx, hT c y hy]
    have hxy' : (component A c).val.graph.Adj (componentIndex c x hx)
        (componentIndex c y hy) := by
      change A.graph.Adj (componentVertex c (componentIndex c x hx))
        (componentVertex c (componentIndex c y hy))
      simpa using hxy
    obtain ⟨u, hu, v, hv, huv⟩ := hed c _ _ hxy'
    exact ⟨componentVertex (f c) u, ⟨u, hu, rfl⟩,
      componentVertex (f c) v, ⟨v, hv, rfl⟩, huv⟩
  · intro x
    let c := A.graph.connectedComponentMk x
    have hx : x ∈ c.supp := rfl
    rw [hT c x hx]
    obtain ⟨u, hu, he⟩ := hl c (componentIndex c x hx)
    change B.label (componentVertex (f c) u) =
      A.label (componentVertex c (componentIndex c x hx)) at he
    exact ⟨componentVertex (f c) u, ⟨u, hu, rfl⟩, by simpa using he⟩

private noncomputable def componentList {k : ℕ} (A : Colored k) :
    List (ConnectedColored k) :=
  List.ofFn (component A ∘ (Finite.equivFin (Components A)).symm)

private noncomputable def componentListIndex {k : ℕ} (A : Colored k) :
    Components A ≃ Fin (componentList A).length :=
  (Finite.equivFin (Components A)).trans (finCongr (by simp [componentList]))

@[simp] private theorem componentList_get {k : ℕ} (A : Colored k)
    (i : Fin (componentList A).length) :
    (componentList A).get i = component A ((componentListIndex A).symm i) :=
  List.get_ofFn (component A ∘ (Finite.equivFin (Components A)).symm) i

private theorem model_of_componentList {k : ℕ} {A B : Colored k}
    (h : List.SublistForall₂
      (fun X Y : ConnectedColored k => Model X.val Y.val) (componentList A) (componentList B)) :
    Model A B := by
  obtain ⟨l, hp, hs⟩ := List.sublistForall₂_iff.mp h
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
  let p : Fin (componentList A).length ≃ Fin l.length := finCongr hp.length_eq
  let g : Components A ↪ Components B :=
    (((componentListIndex A).toEmbedding.trans p.toEmbedding).trans f.toEmbedding).trans
      (componentListIndex B).symm.toEmbedding
  apply model_of_component_matching g
  intro c
  let i := componentListIndex A c
  have hr : Model ((componentList A).get i).val (l.get (p i)).val := hp.get i.isLt (p i).isLt
  rw [hf (p i), componentList_get, componentList_get, Equiv.symm_apply_apply] at hr
  exact hr

/-- If the label-preserving model relation is well-quasi-ordered on finite connected graphs,
it is well-quasi-ordered on all finite graphs. -/
theorem wellQuasiOrdered_of_connected {k : ℕ}
    (tr : ∀ {A B C : Colored k}, Model A B → Model B C → Model A C)
    (hconn : WellQuasiOrdered
      (fun X Y : {A : Colored k // A.graph.Connected} => Model X.val Y.val)) :
    WellQuasiOrdered (@Model k) := by
  let r : ConnectedColored k → ConnectedColored k → Prop := fun X Y => Model X.val Y.val
  let inst : IsPreorder (ConnectedColored k) r :=
    { refl := fun X => by
        obtain ⟨_, _, _, h⟩ := hconn (fun _ => X)
        exact h
      trans := fun _ _ _ => tr }
  have hp := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ r
    (Set.partiallyWellOrderedOn_univ_iff.mpr hconn)
  intro A
  obtain ⟨i, j, hij, hsub⟩ := hp.exists_lt (f := componentList ∘ A)
    (fun _ _ _ => Set.mem_univ _)
  exact ⟨i, j, hij, model_of_componentList hsub⟩

end MinorLabels
