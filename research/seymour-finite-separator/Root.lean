import Labels
import OMAReductions.R_opg_seymours_self_minor_conjecture_R4

open SimpleGraph
open MinorLabels

theorem rooted_of_wqo (h : ∀ k, WellQuasiOrdered (@MinorLabels.Model k)) :
    OMA.R_opg_seymours_self_minor_conjecture_R4.H1 := by
  classical
  intro V G S P hFinite _ _
  let piece (n : ℕ) : Set V := (↑S : Set V) ∪ P n
  let pieceFintype (n : ℕ) : Fintype (piece n) := (S.finite_toSet.union (hFinite n)).fintype
  let index (n : ℕ) : piece n ≃ Fin (Fintype.card (piece n)) := Fintype.equivFin (piece n)
  let vertex (n : ℕ) (u : Fin (Fintype.card (piece n))) : V := (index n).symm u
  have vertex_index (n : ℕ) (x : piece n) : vertex n (index n x) = (x : V) := by
    simp [vertex]
  have vertex_injective (n : ℕ) : Function.Injective (vertex n) :=
    Subtype.val_injective.comp (index n).symm.injective
  let label (x : V) : Fin (S.card + 1) :=
    if hx : x ∈ S then (S.equivFin ⟨x, hx⟩).castSucc else Fin.last S.card
  have eq_of_root_label {x y : V} (hx : x ∈ S) (hxy : label y = label x) : y = x := by
    by_cases hy : y ∈ S
    · have he : S.equivFin ⟨y, hy⟩ = S.equivFin ⟨x, hx⟩ := by
        simpa only [label, dif_pos hx, dif_pos hy, Fin.castSucc_inj] using hxy
      exact congrArg Subtype.val (S.equivFin.injective he)
    · have he : Fin.last S.card = (S.equivFin ⟨x, hx⟩).castSucc := by
        simpa only [label, dif_pos hx, dif_neg hy] using hxy
      exact (Fin.castSucc_ne_last _ he.symm).elim
  let colored (n : ℕ) : Colored (S.card + 1) :=
    ⟨Fintype.card (piece n), G.comap (vertex n), label ∘ vertex n⟩
  obtain ⟨i, j, hij, M, hConnected, hDisjoint, hAdjacent, hLabel⟩ := h _ colored
  let branch (x : V) : Set V :=
    if hx : x ∈ piece i then vertex j '' M (index i ⟨x, hx⟩) else ∅
  have branch_of_mem {x : V} (hx : x ∈ piece i) :
      branch x = vertex j '' M (index i ⟨x, hx⟩) := by
    simp only [branch, dif_pos hx]
  have connected {x : V} (hx : x ∈ piece i) : (G.induce (branch x)).Connected := by
    rw [branch_of_mem hx]
    let f : ((colored j).graph.induce (M (index i ⟨x, hx⟩))) →g
        G.induce (vertex j '' M (index i ⟨x, hx⟩)) :=
      { toFun := fun u => ⟨vertex j u, ⟨u, u.property, rfl⟩⟩
        map_rel' := fun h => h }
    apply Connected.map f _ (hConnected _)
    rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  have disjoint {x y : V} (hx : x ∈ piece i) (hy : y ∈ piece i) (hxy : x ≠ y) :
      Disjoint (branch x) (branch y) := by
    rw [branch_of_mem hx, branch_of_mem hy]
    have hIndices : index i ⟨x, hx⟩ ≠ index i ⟨y, hy⟩ := by
      intro he
      exact hxy (congrArg Subtype.val ((index i).injective he))
    rw [Set.disjoint_left]
    rintro z ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
    obtain rfl := vertex_injective j huv
    exact Set.disjoint_left.mp (hDisjoint hIndices) hu hv
  have adjacent {x y : V} (hx : x ∈ piece i) (hy : y ∈ piece i) (hxy : G.Adj x y) :
      ∃ u ∈ branch x, ∃ v ∈ branch y, G.Adj u v := by
    rw [branch_of_mem hx, branch_of_mem hy]
    have hEdge : (colored i).graph.Adj (index i ⟨x, hx⟩) (index i ⟨y, hy⟩) := by
      change G.Adj (vertex i (index i ⟨x, hx⟩)) (vertex i (index i ⟨y, hy⟩))
      simpa only [vertex_index] using hxy
    obtain ⟨u, hu, v, hv, huv⟩ := hAdjacent _ _ hEdge
    exact ⟨vertex j u, ⟨u, hu, rfl⟩, vertex j v, ⟨v, hv, rfl⟩, huv⟩
  have root_mem (x : V) (hx : x ∈ S) : x ∈ branch x := by
    have hxi : x ∈ piece i := Or.inl hx
    obtain ⟨u, hu, hux⟩ := hLabel (index i ⟨x, hxi⟩)
    change label (vertex j u) = label (vertex i (index i ⟨x, hxi⟩)) at hux
    rw [vertex_index] at hux
    rw [branch_of_mem hxi]
    exact ⟨u, hu, eq_of_root_label hx hux⟩
  have lands {x z : V} (hx : x ∈ piece i) (hz : z ∈ branch x) :
      z ∈ P j ∨ (x ∈ S ∧ z = x) := by
    have hzj : z ∈ piece j := by
      rw [branch_of_mem hx] at hz
      obtain ⟨u, _, rfl⟩ := hz
      exact ((index j).symm u).property
    rcases hzj with hzS | hzP
    · have hxz : x = z := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint hx (Or.inl hzS) hne) hz (root_mem z hzS)
      exact Or.inr ⟨hxz.symm ▸ hzS, hxz.symm⟩
    · exact Or.inl hzP
  refine ⟨i, j, hij, ?_⟩
  constructor
  constructor
  case branch => exact branch
  case connected => exact fun _ hx => connected hx
  case disjoint => exact @disjoint
  case adjacent => exact @adjacent
  case root_mem => exact root_mem
  case lands => exact @lands
