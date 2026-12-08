import Mathlib

open scoped BigOperators

namespace Finset

/-- A family of subsets with pairwise intersections of size at most one
uses each two-element subset of the ambient set at most once. -/
theorem card_choose_two_sum_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (D : Finset β) (B : α → Finset β)
    (hsub : ∀ u ∈ U, B u ⊆ D)
    (hinter : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → (B u ∩ B v).card ≤ 1) :
    ∑ u ∈ U, (B u).card.choose 2 ≤ D.card.choose 2 := by
  have hdisj : (U : Set α).PairwiseDisjoint (fun u => (B u).powersetCard 2) := by
    intro u hu v hv huv
    refine Finset.disjoint_left.mpr ?_
    intro p hpu hpv
    obtain ⟨hpu, hp⟩ := Finset.mem_powersetCard.mp hpu
    have hpv := (Finset.mem_powersetCard.mp hpv).1
    have hpinter : p ⊆ B u ∩ B v := fun x hx =>
      Finset.mem_inter.mpr ⟨hpu hx, hpv hx⟩
    have hcard := (Finset.card_le_card hpinter).trans (hinter u hu v hv huv)
    omega
  have hunion :
      (U.biUnion fun u => (B u).powersetCard 2) ⊆ D.powersetCard 2 := by
    intro p hp
    obtain ⟨u, hu, hp⟩ := Finset.mem_biUnion.mp hp
    exact Finset.powersetCard_mono (hsub u hu) hp
  calc
    ∑ u ∈ U, (B u).card.choose 2 =
        ∑ u ∈ U, ((B u).powersetCard 2).card := by
      simp only [Finset.card_powersetCard]
    _ = (U.biUnion fun u => (B u).powersetCard 2).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (D.powersetCard 2).card := Finset.card_le_card hunion
    _ = D.card.choose 2 := Finset.card_powersetCard 2 D

end Finset



namespace Erdos60Defect

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Middle edges of the three-step walks between specified endpoints. -/
def paths (u v : V) : Finset (V × V) :=
  univ.filter fun p => G.Adj u p.1 ∧ G.Adj p.1 p.2 ∧ G.Adj p.2 v

/-- Vertices other than v with no two-step walk to v. -/
def defect (v : V) : Finset V :=
  univ.filter fun x => x ≠ v ∧ ¬ ∃ y, G.Adj x y ∧ G.Adj y v

omit [Fintype V] [DecidableRel G.Adj] in
theorem common_unique (hf : (cycleGraph 4).Free G) {a b x y : V} (hab : a ≠ b)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  by_contra hxy
  let f : Fin 4 → V := ![a,x,b,y]
  apply hf
  refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact hax | exact hbx | exact hay | exact hby
      | exact hax.symm | exact hbx.symm | exact hay.symm | exact hby.symm
      | exact absurd h (by decide)
  · have ha := hax.ne
    have hb := hbx.ne
    have hc := hay.ne
    have hd := hby.ne
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, ne_comm]

theorem first_image {u v : V} (hn : ¬G.Adj u v) :
    (paths G u v).image Prod.fst = G.neighborFinset u \ defect G v := by
  ext x
  simp only [Finset.mem_image, paths, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, mem_neighborFinset, defect, Prod.exists]
  constructor
  · rintro ⟨a,b,⟨h₁,h₂,h₃⟩,rfl⟩
    exact ⟨h₁, fun h => h.2 ⟨b,h₂,h₃⟩⟩
  · rintro ⟨h,h'⟩
    have hx : x ≠ v := fun e => hn (e ▸ h)
    by_contra! none
    apply h' ⟨hx, ?_⟩
    rintro ⟨b,h₂,h₃⟩
    exact none x b ⟨h,h₂,h₃⟩ rfl

theorem degree_partition (hf : (cycleGraph 4).Free G) {u v : V} (hn : ¬G.Adj u v) :
    (paths G u v).card + (G.neighborFinset u ∩ defect G v).card = G.degree u := by
  classical
  have inj : Set.InjOn Prod.fst (↑(paths G u v) : Set (V × V)) := by
    rintro ⟨a,b⟩ h ⟨c,d⟩ h' e
    change a = c at e
    subst c
    have h₁ : G.Adj u a ∧ G.Adj a b ∧ G.Adj b v := (Finset.mem_filter.mp h).2
    have h₂ : G.Adj u a ∧ G.Adj a d ∧ G.Adj d v := (Finset.mem_filter.mp h').2
    have hav : a ≠ v := fun e => hn (e ▸ h₁.1)
    congr 1
    exact common_unique G hf hav h₁.2.1 h₁.2.2.symm h₂.2.1 h₂.2.2.symm
  rw [← Finset.card_image_of_injOn inj, first_image G hn, ← G.card_neighborFinset_eq_degree]
  exact Finset.card_sdiff_add_card_inter _ _

theorem defect_count (hf : (cycleGraph 4).Free G) (v : V) :
    (defect G v).card + 1 + ∑ w ∈ G.neighborFinset v, (G.degree w - 1) = Fintype.card V := by
  classical
  let B (w : V) := (G.neighborFinset w).erase v
  let S := (G.neighborFinset v).biUnion B
  have disj : (↑(G.neighborFinset v) : Set V).PairwiseDisjoint B := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro x hax hbx
    have h₁ := Finset.mem_erase.mp hax
    have h₂ := Finset.mem_erase.mp hbx
    exact h₁.1 (common_unique G hf hab ((G.mem_neighborFinset _ _).mp h₁.2)
      ((G.mem_neighborFinset _ _).mp h₂.2) ((G.mem_neighborFinset _ _).mp ha).symm
      ((G.mem_neighborFinset _ _).mp hb).symm)
  have siz : S.card = ∑ w ∈ G.neighborFinset v, (G.degree w - 1) := by
    rw [Finset.card_biUnion disj]
    apply Finset.sum_congr rfl
    intro w hw
    have : v ∈ G.neighborFinset w := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hw).symm
    simp [B, Finset.card_erase_of_mem this]
  have hv : v ∉ S := by simp [S,B]
  have partition : defect G v = Finset.univ \ insert v S := by
    ext x
    simp only [defect, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_insert, S, Finset.mem_biUnion, B, Finset.mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨hne,hn⟩ (e|⟨w,hw,hx⟩)
      · exact hne e
      · exact hn ⟨w,hx.2.symm,hw.symm⟩
    · intro h
      refine ⟨fun e => h (Or.inl e), ?_⟩
      rintro ⟨w,hw,hv⟩
      exact h (Or.inr ⟨w,hv.symm,(fun e => h (Or.inl e)),hw.symm⟩)
  have sizeunion := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert v S))
  rw [← partition, Finset.card_insert_of_notMem hv, Finset.card_univ, siz] at sizeunion
  omega

/-- A missing edge has many completions when the two-step shell of v and
the degree of u cannot fit disjointly on the other vertices. -/
theorem paths_lower (hf : (cycleGraph 4).Free G) {u v : V} (hn : ¬G.Adj u v) :
    G.degree u + (∑ w ∈ G.neighborFinset v, (G.degree w - 1)) + 1 ≤
      Fintype.card V + (paths G u v).card := by
  have h₁ := degree_partition G hf hn
  have h₂ := defect_count G hf v
  have h₃ : (G.neighborFinset u ∩ defect G v).card ≤ (defect G v).card :=
    Finset.card_le_card Finset.inter_subset_right
  omega

theorem two_paths_of_min_degree (hf : (cycleGraph 4).Free G) {u v : V}
    (hn : ¬G.Adj u v) {d : ℕ} (hd : ∀ w, d ≤ G.degree w)
    (order : Fintype.card V < d^2) : 2 ≤ (paths G u v).card := by
  classical
  have hs : ∑ w ∈ G.neighborFinset v, (d-1) ≤ ∑ w ∈ G.neighborFinset v, (G.degree w-1) :=
    Finset.sum_le_sum fun w _ => Nat.sub_le_sub_right (hd w) 1
  simp only [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree] at hs
  have hp := paths_lower G hf hn
  have hm := Nat.mul_le_mul_right (d-1) (hd v)
  have hd0 : 0 < d := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at order
  have hsplit : d + d * (d-1) = d^2 := by
    have h := Nat.sub_add_cancel (show 1 ≤ d by omega)
    calc
      _ = d * ((d-1)+1) := by ring
      _ = _ := by rw [h]; ring
  have hs' : d * (d-1) ≤ ∑ w ∈ G.neighborFinset v, (G.degree w-1) := hm.trans hs
  have hu := hd u
  omega

/-- All missing endpoints with at most k paths compete for distinct pairs
inside the same defect set. This controls the whole family at v. -/
theorem exceptional_packing (hf : (cycleGraph 4).Free G) {v : V} (U : Finset V) (k : ℕ)
    (hn : ∀ u ∈ U, ¬G.Adj u v) (few : ∀ u ∈ U, (paths G u v).card ≤ k) :
    ∑ u ∈ U, (G.degree u - k).choose 2 ≤ (defect G v).card.choose 2 := by
  classical
  let B (u : V) := G.neighborFinset u ∩ defect G v
  have hcard (u) (hu : u ∈ U) : G.degree u - k ≤ (B u).card := by
    have h := degree_partition G hf (hn u hu)
    have h' := few u hu
    change G.degree u - k ≤ (G.neighborFinset u ∩ defect G v).card
    omega
  apply le_trans (Finset.sum_le_sum (fun u hu => Nat.choose_le_choose 2 (hcard u hu)))
  apply Finset.card_choose_two_sum_le
  · exact fun _ _ => Finset.inter_subset_right
  · intro u _ w _ huw
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have hux := (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1
    have hwx := (Finset.mem_inter.mp (Finset.mem_inter.mp hx).2).1
    have huy := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1
    have hwy := (Finset.mem_inter.mp (Finset.mem_inter.mp hy).2).1
    exact common_unique G hf huw ((G.mem_neighborFinset _ _).mp hux)
      ((G.mem_neighborFinset _ _).mp hwx) ((G.mem_neighborFinset _ _).mp huy)
      ((G.mem_neighborFinset _ _).mp hwy)

/-- A uniform degree floor turns the packing inequality into a bound on
the number of exceptional missing endpoints at a given vertex. -/
theorem exceptional_count (hf : (cycleGraph 4).Free G) {v : V} (U : Finset V) (k d : ℕ)
    (hn : ∀ u ∈ U, ¬G.Adj u v) (few : ∀ u ∈ U, (paths G u v).card ≤ k)
    (degree_floor : ∀ u ∈ U, d ≤ G.degree u) :
    U.card * (d-k).choose 2 ≤ (defect G v).card.choose 2 := by
  have h := exceptional_packing G hf U k hn few
  apply le_trans _ h
  simpa using (Finset.sum_le_sum (fun u (hu : u ∈ U) =>
    Nat.choose_le_choose 2 (Nat.sub_le_sub_right (degree_floor u hu) k)))

#print axioms degree_partition
#print axioms defect_count
#print axioms paths_lower
#print axioms two_paths_of_min_degree
#print axioms exceptional_packing
#print axioms exceptional_count

end Erdos60Defect
namespace OMAProof.Erdos60Insert

open SimpleGraph Finset

private abbrev SquareEdges {V : Type*} (u a b v x y : V) : Prop :=
  (x = u ∧ y = a) ∨ (x = a ∧ y = u) ∨
  (x = a ∧ y = b) ∨ (x = b ∧ y = a) ∨
  (x = b ∧ y = v) ∨ (x = v ∧ y = b) ∨
  (x = v ∧ y = u) ∨ (x = u ∧ y = v)

private theorem orientCycle :
    ∀ i j : Fin 4, (cycleGraph 4).Adj i j →
      ∃ a b : Fin 4,
        (cycleGraph 4).Adj i a ∧ (cycleGraph 4).Adj a b ∧ (cycleGraph 4).Adj b j ∧
        a ≠ j ∧ b ≠ i ∧
        (∀ x : Fin 4, x = i ∨ x = a ∨ x = b ∨ x = j) ∧
        (∀ x y : Fin 4, (cycleGraph 4).Adj x y ↔ SquareEdges i a b j x y) := by
  decide

private lemma squareData {V : Type*} {F G : SimpleGraph V} {u v : V}
    (hfree : (cycleGraph 4).Free F)
    (hadj : ∀ {x y}, G.Adj x y →
      F.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u))
    (S : G.Subgraph) (f : cycleGraph 4 ≃g S.coe) :
    ∃ p : V × V,
      (F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v) ∧
      (∀ x, x ∈ S.verts ↔ x = u ∨ x = p.1 ∨ x = p.2 ∨ x = v) ∧
      (∀ x y, S.Adj x y ↔ SquareEdges u p.1 p.2 v x y) := by
  classical
  let g : Fin 4 → V := fun i => (f i).val
  have hg : Function.Injective g := fun _ _ h => f.injective (Subtype.ext h)
  have adj {i j : Fin 4} : S.Adj (g i) (g j) ↔ (cycleGraph 4).Adj i j :=
    f.map_adj_iff
  have preimage {x : V} (hx : x ∈ S.verts) : ∃ i, g i = x := by
    obtain ⟨i, hi⟩ := f.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have added : ∃ i j : Fin 4, (cycleGraph 4).Adj i j ∧ g i = u ∧ g j = v := by
    by_contra hn
    apply hfree
    refine ⟨⟨⟨g, ?_⟩, hg⟩⟩
    intro i j hij
    rcases hadj (S.adj_sub (adj.mpr hij)) with h | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact h
    · exact (hn ⟨i, j, hij, hi, hj⟩).elim
    · exact (hn ⟨j, i, hij.symm, hj, hi⟩).elim
  obtain ⟨i, j, hij, hi, hj⟩ := added
  obtain ⟨a, b, hia, hab, hbj, haj, hbi, hverts, hedges⟩ := orientCycle i j hij
  have pathEdge {x y : Fin 4} (hxy : (cycleGraph 4).Adj x y)
      (no : ¬ (x = i ∧ y = j)) (nor : ¬ (x = j ∧ y = i)) :
      F.Adj (g x) (g y) := by
    rcases hadj (S.adj_sub (adj.mpr hxy)) with h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact h
    · exact (no ⟨hg (hx.trans hi.symm), hg (hy.trans hj.symm)⟩).elim
    · exact (nor ⟨hg (hx.trans hj.symm), hg (hy.trans hi.symm)⟩).elim
  have hiA := pathEdge hia (fun h => haj h.2) (fun h => hij.ne h.1)
  have hAB := pathEdge hab (fun h => hia.ne h.1.symm) (fun h => hbi h.2)
  have hBj := pathEdge hbj (fun h => hbi h.1) (fun h => hij.ne h.2.symm)
  refine ⟨(g a, g b), ⟨hi ▸ hiA, hAB, hj ▸ hBj⟩, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := preimage hx
      simpa only [← hi, ← hj, hg.eq_iff] using hverts k
    · rw [← hi, ← hj]
      rintro (rfl | rfl | rfl | rfl)
      all_goals exact (f _).property
  · intro x y
    constructor
    · intro hxy
      obtain ⟨k, rfl⟩ := preimage (S.edge_vert hxy)
      obtain ⟨l, rfl⟩ := preimage (S.edge_vert (S.adj_symm hxy))
      simpa only [← hi, ← hj, SquareEdges, hg.eq_iff] using (hedges k l).mp (adj.mp hxy)
    · intro hxy
      rw [← hi, ← hj] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [adj.mpr hia, adj.mpr hia.symm, adj.mpr hab, adj.mpr hab.symm,
        adj.mpr hbj, adj.mpr hbj.symm, adj.mpr hij.symm, adj.mpr hij]

/-- Every four-cycle in a graph obtained by inserting only `uv` into a
four-cycle-free graph gives a distinct ordered pair of internal path vertices. -/
theorem copyCount_le_pathCount {V : Type*} [Fintype V]
    (F G : SimpleGraph V) [DecidableRel F.Adj] (u v : V)
    (hfree : (cycleGraph 4).Free F)
    (hadj : ∀ {x y}, G.Adj x y →
      F.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)) :
    G.copyCount (cycleGraph 4) ≤
      (univ.filter fun p : V × V => F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v).card := by
  classical
  unfold copyCount
  let squares : Finset G.Subgraph := univ.filter fun S => Nonempty (cycleGraph 4 ≃g S.coe)
  let paths : Finset (V × V) := univ.filter fun p => F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v
  change squares.card ≤ paths.card
  have witness (S : squares) : ∃ p : paths,
      (∀ x, x ∈ S.val.verts ↔ x = u ∨ x = p.val.1 ∨ x = p.val.2 ∨ x = v) ∧
      (∀ x y, S.val.Adj x y ↔ SquareEdges u p.val.1 p.val.2 v x y) := by
    obtain ⟨f⟩ := (mem_filter.mp S.property).2
    obtain ⟨p, hp, hv, ha⟩ := squareData hfree @hadj S.val f
    exact ⟨⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩, hv, ha⟩
  choose orient horient using witness
  have hinj : Function.Injective orient := by
    intro S T he
    apply Subtype.ext
    apply Subgraph.ext
    · ext x
      rw [(horient S).1, (horient T).1, he]
    · funext x y
      apply propext
      rw [(horient S).2, (horient T).2, he]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective orient hinj

/-- The upper bound for the union with the single edge `uv`. -/
theorem copyCount_sup_edge_le_pathCount {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (u v : V)
    (hfree : (cycleGraph 4).Free F) :
    (F ⊔ edge u v).copyCount (cycleGraph 4) ≤
      (univ.filter fun p : V × V => F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v).card := by
  apply copyCount_le_pathCount F (F ⊔ edge u v) u v hfree
  intro x y h
  change F.Adj x y ∨ (edge u v).Adj x y at h
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ((edge_adj u v x y).mp h).1

#print axioms copyCount_le_pathCount
#print axioms copyCount_sup_edge_le_pathCount

end OMAProof.Erdos60Insert


/- The forward injection below is adapted from the merged proof of R1.H2,
upstream blob 6625a6be385964585d5b1dca7f9461004f35e183, under Apache-2.0.
The deletion argument below follows @PianothShaveck's upstream reduction R1. -/
namespace OMAProof.Erdos60ClosePath

open SimpleGraph Finset

/-- The closed walk `u, p.1, p.2, v` as a map from the vertices of the four-cycle. -/
def cyc {n : ℕ} (u v : Fin n) (p : Fin n × Fin n) : Fin 4 → Fin n := ![u, p.1, p.2, v]

/-- The six distinctness facts of a path `u, p.1, p.2, v`. -/
structure Distinct {n : ℕ} (u v : Fin n) (p : Fin n × Fin n) : Prop where
  u1 : u ≠ p.1
  u2 : u ≠ p.2
  uv : u ≠ v
  p12 : p.1 ≠ p.2
  p1v : p.1 ≠ v
  p2v : p.2 ≠ v

theorem cyc_injective {n : ℕ} {u v : Fin n} {p : Fin n × Fin n} (h : Distinct u v p) :
    Function.Injective (cyc u v p) := by
  rcases h with ⟨hu₁, hu₂, huv, hp, h₁v, h₂v⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [cyc] at hij ⊢ <;> simp_all

/-- The four-cycle copy given by a path and the closing edge. -/
def cycCopy {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} {p : Fin n × Fin n}
    (h1 : G.Adj u p.1) (h2 : G.Adj p.1 p.2) (h3 : G.Adj p.2 v) (h4 : G.Adj u v) :
    Distinct u v p → Copy (cycleGraph 4) G := by
  intro hd
  refine ⟨⟨cyc u v p, ?_⟩, cyc_injective hd⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | simp only [cyc]; simp [h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm]

theorem toSubgraph_adj_iff {n : ℕ} {G : SimpleGraph (Fin n)} (c : Copy (cycleGraph 4) G)
    (x y : Fin n) :
    c.toSubgraph.Adj x y ↔ ∃ a b, (cycleGraph 4).Adj a b ∧ c a = x ∧ c b = y := by
  simp [Copy.toSubgraph, Subgraph.map_adj, Relation.Map]

end OMAProof.Erdos60ClosePath

open OMAProof.Erdos60ClosePath SimpleGraph Finset in
theorem Erdos60Defect.pathCount_le_copyCount {n : ℕ} (F G : SimpleGraph (Fin n))
    [DecidableRel F.Adj] (hFG : F ≤ G) (u v : Fin n) (hnot : ¬F.Adj u v) (huv : G.Adj u v) :
    (Erdos60Defect.paths F u v).card ≤ G.copyCount (cycleGraph 4) := by
  classical
  have dist : ∀ p : Fin n × Fin n, F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v →
      Distinct u v p := by
    rintro p ⟨h1, h2, h3⟩
    refine ⟨h1.ne, ?_, huv.ne, h2.ne, ?_, h3.ne⟩
    · rintro e; rw [← e] at h3; exact hnot h3
    · rintro e; rw [e] at h1; exact hnot h1
  let φ : Fin n × Fin n → G.Subgraph := fun p =>
    if h : F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v then
      (cycCopy G (hFG h.1) (hFG h.2.1) (hFG h.2.2) huv (dist p h)).toSubgraph
    else ⊥
  unfold Erdos60Defect.paths copyCount
  apply card_le_card_of_injOn φ
  · intro p hp
    have hp' := (mem_filter.mp hp).2
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, φ, dif_pos hp']
    exact ⟨Copy.isoToSubgraph _⟩
  · intro p hp q hq hpq
    have hp' := (mem_filter.mp (mem_coe.mp hp)).2
    have hq' := (mem_filter.mp (mem_coe.mp hq)).2
    simp only [φ, dif_pos hp', dif_pos hq'] at hpq
    have dp := dist p hp'
    have dq := dist q hq'
    let cp := cycCopy G (hFG hp'.1) (hFG hp'.2.1) (hFG hp'.2.2) huv dp
    have a1 := (toSubgraph_adj_iff cp u p.1).mpr ⟨0, 1, by decide, rfl, rfl⟩
    have a2 := (toSubgraph_adj_iff cp p.2 v).mpr ⟨2, 3, by decide, rfl, rfl⟩
    dsimp only [cp] at a1 a2
    rw [hpq, toSubgraph_adj_iff] at a1 a2
    obtain ⟨a, b, hab, ha, hb⟩ := a1
    obtain ⟨c, d, hcd, hc, hd⟩ := a2
    have ha₀ : a = 0 := cyc_injective dq (show cyc u v q a = cyc u v q 0 from ha)
    have hd₃ : d = 3 := cyc_injective dq (show cyc u v q d = cyc u v q 3 from hd)
    subst a
    subst d
    have e1 : q.1 = p.1 := by
      fin_cases b <;> first
        | exact absurd hab (by decide)
        | simpa [cycCopy, cyc] using hb
        | exfalso; exact dp.p1v (by simpa [cycCopy, cyc] using hb.symm)
    have e2 : q.2 = p.2 := by
      fin_cases c <;> first
        | exact absurd hcd (by decide)
        | simpa [cycCopy, cyc] using hc
        | exfalso; exact dp.u2 (by simpa [cycCopy, cyc] using hc)
    exact Prod.ext e1.symm e2.symm

namespace Erdos60Defect
open SimpleGraph Finset Filter

theorem copies_after_insertion {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (hf : (cycleGraph 4).Free F) {u v : Fin n} (ne : u ≠ v) (hn : ¬F.Adj u v) :
    (F ⊔ edge u v).copyCount (cycleGraph 4) = (paths F u v).card := by
  apply Nat.le_antisymm (OMAProof.Erdos60Insert.copyCount_sup_edge_le_pathCount F u v hf)
  exact pathCount_le_copyCount F _ le_sup_left u v hn (Or.inr ((edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl,rfl⟩,ne⟩))

private theorem ncard_edges {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

def twoCopiesAt (n : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    extremalNumber n (cycleGraph 4) < G.edgeSet.ncard → 2 ≤ G.copyCount (cycleGraph 4)

def twoPathsAt (n : ℕ) : Prop :=
  ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], (cycleGraph 4).Free F →
    F.edgeSet.ncard = extremalNumber n (cycleGraph 4) →
    ∀ u v, u ≠ v → ¬F.Adj u v → 2 ≤ (paths F u v).card

/-- The extremal nonedge criterion is necessary and sufficient at each individual order. -/
theorem twoCopiesAt_iff_twoPathsAt (n : ℕ) : twoCopiesAt n ↔ twoPathsAt n := by
  constructor
  · intro h F _ hf he u v ne hn
    classical
    have excess : extremalNumber n (cycleGraph 4) < (F ⊔ edge u v).edgeFinset.card := by
      rw [F.card_edgeFinset_sup_edge hn ne, ← ncard_edges F, he]
      omega
    rw [← copies_after_insertion F hf ne hn]
    rw [← ncard_edges] at excess
    exact h _ excess
  · intro h G _ excess
    classical
    by_contra! hfew
    let F := G.killCopies (cycleGraph 4)
    have nonemptyCycle : cycleGraph 4 ≠ ⊥ := fun e =>
      (show (cycleGraph 4).Adj 0 1 by decide) |> fun ha => (show ¬(⊥ : SimpleGraph (Fin 4)).Adj 0 1 by decide) (e ▸ ha)
    have free : (cycleGraph 4).Free F := free_killCopies nonemptyCycle
    have upper := card_edgeFinset_le_extremalNumber free
    rw [← ncard_edges, Fintype.card_fin] at upper
    have lower : G.edgeFinset.card - G.copyCount (cycleGraph 4) ≤ F.edgeFinset.card :=
      le_card_edgeFinset_killCopies
    rw [← ncard_edges, ← ncard_edges] at lower
    have eq : F.edgeSet.ncard = extremalNumber n (cycleGraph 4) := by omega
    have sub : F ≤ G := killCopies_le_left
    obtain ⟨u,v,hg,hn⟩ : ∃ u v, G.Adj u v ∧ ¬ F.Adj u v := by
      by_contra! allEdges
      have e := le_antisymm sub allEdges
      rw [e] at upper
      omega
    exact (not_le_of_gt hfew) ((h F free eq u v hg.ne hn).trans (pathCount_le_copyCount F G sub u v hn hg))

/-- Sufficient numerical condition at an individual order using the growth
of the extremal number upon adding one vertex. -/
theorem twoCopiesAt_of_extremal_growth (n : ℕ)
    (hg : n < (extremalNumber n (cycleGraph 4) - extremalNumber (n-1) (cycleGraph 4))^2) :
    twoCopiesAt n := by
  rw [twoCopiesAt_iff_twoPathsAt]
  intro F _ hf equal u v _ hn
  apply two_paths_of_min_degree F hf hn (d := extremalNumber n (cycleGraph 4) - extremalNumber (n-1) (cycleGraph 4))
  · intro w
    have hw := card_edgeFinset_deleteIncidenceSet_le_extremalNumber hf w
    rw [F.card_edgeFinset_deleteIncidenceSet, ← ncard_edges, equal, Fintype.card_fin] at hw
    omega
  · simpa using hg


/-- At an order satisfying the numerical growth condition the conclusion uses
the unlabelled subgraphs and the edge-count convention of Formal Conjectures. -/
theorem two_subgraphs_of_extremal_growth {n : ℕ}
    (hg : n < (extremalNumber n (cycleGraph 4) - extremalNumber (n-1) (cycleGraph 4))^2)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (excess : extremalNumber n (cycleGraph 4) < G.edgeFinset.card) :
    2 ≤ {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard := by
  classical
  have h := twoCopiesAt_of_extremal_growth n hg G (by rwa [ncard_edges])
  convert h using 1
  rw [Set.ncard_eq_toFinset_card', copyCount]
  apply congrArg Finset.card
  ext S
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter_univ]
  exact ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩

#print axioms two_subgraphs_of_extremal_growth

#print axioms copies_after_insertion
#print axioms twoCopiesAt_iff_twoPathsAt
#print axioms twoCopiesAt_of_extremal_growth
end Erdos60Defect
