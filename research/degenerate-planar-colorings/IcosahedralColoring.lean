import OMAStatements.S_opg_degenerate_colorings_of_planar_graphs
import Mathlib

/-!
# Degenerate five-coloring of the icosahedral graph

The 12-vertex graph has a certified straight-line drawing with integer coordinates.
A single five-coloring passes the degeneracy test on each of the 30 nonempty proper
sets of colors. For this coloring simultaneous low-degree deletion takes at most
four rounds separately on each such set. No five-coloring admits a single vertex
order witnessing *all* the bounds. Local graph covers inherit the positive result
by injectivity of the map on each neighborhood.

Main declarations: Icosahedron.planar_example, Icosahedron.no_common_order and
Icosahedron.of_local_map. The geometric input uses IntegerDrawing.planar, a
general certificate for straight-line drawings based on integer determinants.
-/

namespace Icosahedron

open OMA.S_opg_degenerate_colorings_of_planar_graphs (DegenerateOn)

/-- The poles are 0 and 11, with rings 1 through 5 and 6 through 10.
The lower ring vertex indexed by i joins the upper vertices indexed by i and i+1. -/
private def forward (a b : Fin 12) : Prop :=
  (a = 0 ∧ 1 ≤ b.val ∧ b.val ≤ 5) ∨
  (a = 11 ∧ 6 ≤ b.val ∧ b.val ≤ 10) ∨
  (1 ≤ a.val ∧ a.val ≤ 5 ∧ b.val = a.val % 5 + 1) ∨
  (6 ≤ a.val ∧ a.val ≤ 10 ∧ b.val = (a.val - 5) % 5 + 6) ∨
  (6 ≤ a.val ∧ a.val ≤ 10 ∧
    (b.val = a.val - 5 ∨ b.val = (a.val - 5) % 5 + 1))

private instance (a b : Fin 12) : Decidable (forward a b) := by
  unfold forward
  infer_instance

def graph : SimpleGraph (Fin 12) where
  Adj a b := a ≠ b ∧ (forward a b ∨ forward b a)
  symm := ⟨fun _ _ ⟨hne, he⟩ => ⟨hne.symm, he.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel graph.Adj := fun a b => by
  change Decidable (a ≠ b ∧ (forward a b ∨ forward b a))
  infer_instance

def color (v : Fin 12) : Fin 5 := ![0, 1, 2, 1, 2, 3, 0, 4, 0, 1, 4, 3] v

private theorem color_valid : ∀ a b, graph.Adj a b → color a ≠ color b := by
  decide

def coloring : graph.Coloring (Fin 5) := SimpleGraph.Coloring.mk color fun {a b} => color_valid a b

theorem degree_five : ∀ v, graph.degree v = 5 := by
  decide

/-- At each round, delete all vertices with at most d neighbors left. -/
private def peel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : ℕ)
    (U : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => U
  | r + 1 =>
    let S := peel G d U r
    S.filter fun v => d < (S.filter (G.Adj v)).card

private theorem degenerateOn_of_peel {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : ℕ) (U : Finset (Fin n)) (rounds : ℕ) (h : peel G d U rounds = ∅) :
    DegenerateOn G (↑U : Set (Fin n)) d := by
  intro T hTU hT
  by_contra! high
  have stay : ∀ r, T ⊆ peel G d U r := by
    intro r
    induction r with
    | zero => exact hTU
    | succ r ih =>
      intro v hv
      have hdegree := high v hv
      rw [Finset.filter_congr_decidable T (G.Adj v) (fun _ => Classical.propDecidable _)] at hdegree
      refine Finset.mem_filter.mpr ⟨ih hv, hdegree.trans_le ?_⟩
      exact Finset.card_le_card fun w hw =>
        Finset.mem_filter.mpr
          ⟨ih (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  exact hT.ne_empty (Finset.subset_empty.mp (h ▸ stay rounds))

private def colorVertices (K : Finset (Fin 5)) : Finset (Fin 12) :=
  Finset.univ.filter fun v => color v ∈ K

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem four_rounds :
    ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      peel graph (K.card - 1) (colorVertices K) 4 = ∅ := by
  decide

theorem coloring_degenerate (K : Finset (Fin 5)) (hk₁ : 1 ≤ K.card) (hk₄ : K.card ≤ 4) :
    DegenerateOn graph {v | coloring v ∈ K} (K.card - 1) := by
  have hU : (↑(colorVertices K) : Set (Fin 12)) = {v | coloring v ∈ K} := by
    ext v
    change v ∈ colorVertices K ↔ color v ∈ K
    simp [colorVertices]
  rw [← hU]
  exact degenerateOn_of_peel graph (K.card - 1) (colorVertices K) 4 (four_rounds K hk₁ hk₄)

theorem exists_coloring :
    ∃ C : graph.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn graph {v | C v ∈ K} (K.card - 1) :=
  ⟨coloring, coloring_degenerate⟩

end Icosahedron

namespace IntegerDrawing

open OMA.S_opg_degenerate_colorings_of_planar_graphs
open Set

def det (a b c : ℤ × ℤ) : ℤ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def side (a b c d : ℤ × ℤ) : Prop :=
  (0 ≤ det a b c ∧ 0 ≤ det a b d ∧ 0 < det a b c + det a b d) ∨
  (det a b c ≤ 0 ∧ det a b d ≤ 0 ∧ det a b c + det a b d < 0)

instance (a b c d : ℤ × ℤ) : Decidable (side a b c d) := by unfold side; infer_instance

private def point (a : ℤ × ℤ) : ℝ × ℝ := (a.1, a.2)

private def segment (a b : ℤ × ℤ) (t : ℝ) : ℝ × ℝ :=
  ((a.1 : ℝ) + t * ((b.1 : ℝ) - a.1), (a.2 : ℝ) + t * ((b.2 : ℝ) - a.2))

private def cross (a b : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  ((b.1 : ℝ) - a.1) * (p.2 - a.2) - ((b.2 : ℝ) - a.2) * (p.1 - a.1)

private theorem cross_point (a b c : ℤ × ℤ) : cross a b (point c) = (det a b c : ℝ) := by
  simp [cross,point,det]

private theorem cross_segment (a b c d : ℤ × ℤ) (t : ℝ) :
    cross a b (segment c d t) = (1-t)*(det a b c : ℝ) + t*(det a b d : ℝ) := by
  simp [cross,segment,det]
  ring

private theorem cross_zero (a b : ℤ × ℤ) (t : ℝ) : cross a b (segment a b t) = 0 := by
  unfold cross segment
  dsimp only
  ring

private theorem point_injective : Function.Injective point := by
  intro a b h
  apply Prod.ext
  · have he : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst h
    exact_mod_cast he
  · have he : (a.2 : ℝ) = (b.2 : ℝ) := congrArg Prod.snd h
    exact_mod_cast he

private theorem segment_injective {a b : ℤ × ℤ} (h : a ≠ b) :
    Function.Injective (segment a b) := by
  intro s t eq
  by_cases hx : a.1 = b.1
  · have hy : a.2 ≠ b.2 := fun e => h (Prod.ext hx e)
    have hr : (b.2 : ℝ) - a.2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy.symm)
    have he := congrArg Prod.snd eq
    change (a.2 : ℝ) + s * ((b.2 : ℝ) - a.2) = _ at he
    exact mul_right_cancel₀ hr (add_left_cancel he)
  · have hr : (b.1 : ℝ) - a.1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hx))
    have he := congrArg Prod.fst eq
    change (a.1 : ℝ) + s * ((b.1 : ℝ) - a.1) = _ at he
    exact mul_right_cancel₀ hr (add_left_cancel he)

private theorem weighted_pos {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < x+y)
    (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < (1-t)*x + t*y := by
  have h1 : 0 < 1-t := sub_pos.mpr ht.2
  rcases lt_or_eq_of_le hx with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos h1 h) (mul_nonneg ht.1.le hy)
  · rw [← h] at hp ⊢
    simpa using mul_pos ht.1 (by linarith : 0 < y)

private theorem different {a b c d : ℤ × ℤ} (hs : side a b c d)
    (s : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : segment a b s ≠ segment c d t := by
  intro he
  have hz := congrArg (cross a b) he
  rw [cross_zero, cross_segment] at hz
  rcases hs with ⟨hc,hd,hp⟩ | ⟨hc,hd,hp⟩
  · have h := weighted_pos (x := (det a b c : ℝ)) (y := (det a b d : ℝ))
      (by exact_mod_cast hc) (by exact_mod_cast hd) (by exact_mod_cast hp) ht
    linarith
  · have h := weighted_pos (x := -(det a b c : ℝ)) (y := -(det a b d : ℝ))
      (by exact_mod_cast (by omega : 0 ≤ -det a b c))
      (by exact_mod_cast (by omega : 0 ≤ -det a b d))
      (by exact_mod_cast (by omega : 0 < -det a b c + -det a b d)) ht
    linarith

theorem planar {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℤ × ℤ)
    (inj : Function.Injective p)
    (third : ∀ a b v, a < b → G.Adj a b → v ≠ a → v ≠ b → det (p a) (p b) (p v) ≠ 0)
    (sep : ∀ a b c d, a < b → c < d → G.Adj a b → G.Adj c d → (a,b) ≠ (c,d) →
      side (p a) (p b) (p c) (p d) ∨ side (p c) (p d) (p a) (p b)) : Planar G := by
  let arc (e : Edge G) := segment (p e.val.1) (p e.val.2)
  refine ⟨point ∘ p, point_injective.comp inj, arc, ?_, ?_, ?_⟩
  · intro e
    have ne : p e.val.1 ≠ p e.val.2 := inj.ne e.property.1.ne
    refine ⟨?_, (segment_injective ne).injOn, ?_, ?_⟩
    · change ContinuousOn (segment _ _) _
      unfold segment
      fun_prop
    · simp [arc, segment, point, Function.comp_apply]
    · simp [arc, segment, point, Function.comp_apply]
  · intro e v h
    obtain ⟨t,ht,eq⟩ := h
    have ne : p e.val.1 ≠ p e.val.2 := inj.ne e.property.1.ne
    by_cases ha : v = e.val.1
    · have he : arc e t = arc e 0 := by simpa [ha,arc,segment,point] using eq
      have := segment_injective ne he
      exact ht.1.ne' this
    by_cases hb : v = e.val.2
    · have he : arc e t = arc e 1 := by simpa [hb,arc,segment,point] using eq
      have := segment_injective ne he
      exact ht.2.ne this
    have hc := congrArg (cross (p e.val.1) (p e.val.2)) eq
    change cross _ _ (segment _ _ t) = cross _ _ (point (p v)) at hc
    rw [cross_zero,cross_point] at hc
    exact third _ _ v e.property.1 e.property.2 ha hb (by exact_mod_cast hc.symm)
  · intro e f h
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,eq⟩
    rcases sep _ _ _ _ e.property.1 f.property.1 e.property.2 f.property.2
      (fun eqv => h (Subtype.ext eqv)) with hsep | hsep
    · exact different hsep s ht eq.symm
    · exact different hsep t hs eq

end IntegerDrawing

namespace Icosahedron

open IntegerDrawing
open OMA.S_opg_degenerate_colorings_of_planar_graphs (Planar)

/-- A straight-line drawing with face (0, 1, 2) on the outside. -/
def position (v : Fin 12) : ℤ × ℤ :=
  ![(0, 0), (0, 65), (65, 0), (27, 10), (16, 17), (10, 27),
    (27, 28), (33, 16), (23, 18), (18, 23), (16, 33), (23, 23)] v

private theorem position_injective : Function.Injective position := by
  change ∀ a b : Fin 12, position a = position b → a = b
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem off_edge :
    ∀ a b v : Fin 12, a < b → graph.Adj a b → v ≠ a → v ≠ b →
      det (position a) (position b) (position v) ≠ 0 := by
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem edges_separated :
    ∀ a b c d : Fin 12, a < b → c < d → graph.Adj a b → graph.Adj c d →
      (a, b) ≠ (c, d) →
      side (position a) (position b) (position c) (position d) ∨
        side (position c) (position d) (position a) (position b) := by
  decide

theorem graph_planar : Planar graph :=
  IntegerDrawing.planar graph position position_injective off_edge edges_separated

end Icosahedron

namespace BorodinFold

open OMA.S_opg_degenerate_colorings_of_planar_graphs

theorem pullback {n m : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    (f : G →g H) (hf : ∀ v a b, G.Adj v a → G.Adj v b → f a = f b → a = b)
    (C : H.Coloring (Fin 5))
    (hc : ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn H {v | C v ∈ K} (K.card - 1)) :
    ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn G {v | C v ∈ K} (K.card - 1) := by
  classical
  refine ⟨C.comap f, ?_⟩
  intro K hLower hUpper T hT hNonempty
  have hImageColors : ∀ w ∈ T.image f, w ∈ {v | C v ∈ K} := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    exact hT v hv
  obtain ⟨w, hw, hDegree⟩ :=
    hc K hLower hUpper (T.image f) hImageColors (hNonempty.image f)
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨v, hv, ?_⟩
  have hInjective : Set.InjOn f (↑(T.filter (G.Adj v)) : Set (Fin n)) := by
    intro a ha b hb hab
    exact hf v a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
  have hSubset : (T.filter (G.Adj v)).image f ⊆
      (T.image f).filter (H.Adj (f v)) := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨haT, haAdj⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a, haT, rfl⟩, f.map_adj haAdj⟩
  rw [← Finset.card_image_of_injOn hInjective]
  exact (Finset.card_le_card hSubset).trans hDegree

theorem triangle_cyclic {m : ℕ} {H : SimpleGraph (Fin m)}
    (ht : ¬H.CliqueFree 3) : ¬H.IsAcyclic := by
  intro h
  exact ht (h.cliqueFree (Nat.le_refl 3))

end BorodinFold

namespace Icosahedron

open OMA.S_opg_degenerate_colorings_of_planar_graphs

theorem contains_triangle : ¬ graph.CliqueFree 3 := by
  have tri : graph.IsNClique 3 ({0, 1, 2} : Finset (Fin 12)) := by decide
  exact tri.not_cliqueFree

theorem planar_example :
    6 ≤ (12 : ℕ) ∧ ¬ graph.IsAcyclic ∧ ¬ graph.CliqueFree 3 ∧ Planar graph ∧
    (∀ v, graph.degree v = 5) ∧
    (∃ C : graph.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn graph {v | C v ∈ K} (K.card - 1)) :=
  ⟨by decide, BorodinFold.triangle_cyclic contains_triangle, contains_triangle, graph_planar,
    degree_five, exists_coloring⟩

/-- The coloring also gives the conjectured conclusion on any finite graph that maps
locally injectively into the icosahedral graph, including all its finite graph covers. -/
theorem of_local_map {n : ℕ} {G : SimpleGraph (Fin n)} (f : G →g graph)
    (hf : ∀ v a b, G.Adj v a → G.Adj v b → f a = f b → a = b) :
    ∃ C : G.Coloring (Fin 5), ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 →
      DegenerateOn G {v | C v ∈ K} (K.card - 1) :=
  BorodinFold.pullback f hf coloring coloring_degenerate

end Icosahedron

namespace Icosahedron

open Classical in
/-- No five-coloring of the icosahedral graph admits a single order that satisfies
the earlier-neighbor bound for every set of at most four colors. -/
theorem no_common_order :
    ¬ ∃ (C : graph.Coloring (Fin 5)) (rank : Fin 12 → ℕ),
      Function.Injective rank ∧
        ∀ K : Finset (Fin 5), 1 ≤ K.card → K.card ≤ 4 → ∀ v, C v ∈ K →
          (Finset.univ.filter fun w => graph.Adj v w ∧ C w ∈ K ∧ rank w < rank v).card ≤
            K.card - 1 := by
  rintro ⟨C, rank, hrank, hwidth⟩
  obtain ⟨v, _, hvmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 12)) rank ⟨0, Finset.mem_univ _⟩
  have hearlier (w : Fin 12) (h : graph.Adj v w) : rank w < rank v :=
    lt_of_le_of_ne (hvmax w (Finset.mem_univ w)) fun heq =>
      (graph.ne_of_adj h) (hrank heq).symm
  have hinj : Set.InjOn C (graph.neighborFinset v : Set (Fin 12)) := by
    intro a ha b hb hsame
    by_contra hne
    have hva : graph.Adj v a := (graph.mem_neighborFinset v a).mp ha
    have hvb : graph.Adj v b := (graph.mem_neighborFinset v b).mp hb
    let K : Finset (Fin 5) := {C v, C a}
    have hK : K.card = 2 := by simp [K, C.valid hva]
    have h := hwidth K (by omega) (by omega) v (by simp [K])
    have hsub : ({a, b} : Finset (Fin 12)) ⊆
        Finset.univ.filter (fun w => graph.Adj v w ∧ C w ∈ K ∧ rank w < rank v) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, by simp [K], hearlier _ hva⟩
      · obtain rfl := Finset.mem_singleton.mp hw
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hvb, by simp [K, ← hsame], hearlier _ hvb⟩
    have hpair : ({a, b} : Finset (Fin 12)).card = 2 := by simp [hne, Finset.card_insert_of_notMem]
    have htwo := Finset.card_le_card hsub
    omega
  have hsub : (graph.neighborFinset v).image C ⊆ (Finset.univ : Finset (Fin 5)).erase (C v) := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_erase.mpr ⟨(C.valid ((graph.mem_neighborFinset v w).mp hw)).symm,
      Finset.mem_univ _⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem (Finset.mem_univ _)] at h
  change graph.degree v ≤ _ at h
  simp [degree_five] at h

end Icosahedron
