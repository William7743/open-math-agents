import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Fin.VecNotation

/-! A certificate for the minimum number of green edges in a second Hamilton cycle. -/

namespace SheehanTen

open SimpleGraph

abbrev V := Fin 10

/-- The successor on the green cycles `(0,2,4,6,8)` and `(1,5,9,3,7)`. -/
def greenNext (u : V) : V := (![2, 5, 4, 7, 6, 9, 8, 1, 0, 3] : Fin 10 → V) u

private def graphOfSucc (next : V → V) (noFixed : ∀ u, next u ≠ u) : SimpleGraph V where
  Adj u v := next u = v ∨ next v = u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => h.elim (noFixed u) (noFixed u)⟩

/-- The red Hamilton cycle in cyclic vertex order. -/
def red : SimpleGraph V := graphOfSucc (· + 1) (by decide)

/-- The union of the two green pentagons. -/
def green : SimpleGraph V := graphOfSucc greenNext (by decide)

/-- The four-regular union. -/
def graph : SimpleGraph V := red ⊔ green

instance : DecidableRel red.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidableRel green.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
instance : DecidableRel graph.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

theorem disjoint_colors : ∀ u v, red.Adj u v → ¬ green.Adj u v := by decide

/-- Read the remaining vertices of a cycle and close it at `s`. -/
def closes (G : SimpleGraph V) (s u : V) : List V → Prop
  | [] => G.Adj u s
  | v :: rest => G.Adj u v ∧ closes G s v rest

private def closesDecidable (G : SimpleGraph V) [DecidableRel G.Adj] (s : V) :
    (u : V) → (rest : List V) → Decidable (closes G s u rest)
  | u, [] => inferInstanceAs (Decidable (G.Adj u s))
  | u, v :: rest =>
    letI := closesDecidable G s v rest
    inferInstanceAs (Decidable (G.Adj u v ∧ closes G s v rest))

private instance (G : SimpleGraph V) [DecidableRel G.Adj] (s u : V) (rest : List V) :
    Decidable (closes G s u rest) := closesDecidable G s u rest

/-- A full cyclic vertex order, with the closing vertex implicit. -/
def IsHamiltonOrder (s : V) (rest : List V) : Prop :=
  rest.length = 9 ∧ (s :: rest).Nodup ∧ closes graph s s rest

/-- Cost one for each green edge traversed. -/
def greenCost (u v : V) : ℕ := if green.Adj u v then 1 else 0

/-- The number of green edges, including the closing edge. -/
def greenCount (s u : V) : List V → ℕ
  | [] => greenCost u s
  | v :: rest => greenCost u v + greenCount s v rest

/-- The available next vertices, paired with their green costs. -/
private def choices : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 0), (9, 0), (2, 1), (8, 1)]
  | 1 => [(2, 0), (0, 0), (5, 1), (7, 1)]
  | 2 => [(3, 0), (1, 0), (4, 1), (0, 1)]
  | 3 => [(4, 0), (2, 0), (7, 1), (9, 1)]
  | 4 => [(5, 0), (3, 0), (6, 1), (2, 1)]
  | 5 => [(6, 0), (4, 0), (9, 1), (1, 1)]
  | 6 => [(7, 0), (5, 0), (8, 1), (4, 1)]
  | 7 => [(8, 0), (6, 0), (1, 1), (3, 1)]
  | 8 => [(9, 0), (7, 0), (0, 1), (6, 1)]
  | 9 => [(0, 0), (8, 0), (3, 1), (5, 1)]
  | _ => []

private theorem choices_complete :
    ∀ u v, graph.Adj u v → (v.val, greenCost u v) ∈ choices u.val := by
  decide

/-- Search through unused vertices for exactly the remaining green budget. -/
private def search (s : ℕ) : ℕ → ℕ → List ℕ → ℕ → Bool
  | 0, u, _, budget => (choices u).contains (s, budget)
  | fuel + 1, u, seen, budget =>
    (choices u).any fun (v, cost) =>
      if !seen.contains v && cost.ble budget then
        search s fuel v (v :: seen) (budget - cost)
      else false

/-- Every legal continuation with the given budget is accepted by the search. -/
private theorem search_complete (s u : V) (seen rest : List V)
    (hn : rest.Nodup) (hfresh : ∀ v ∈ rest, v ∉ seen)
    (hclose : closes graph s u rest) :
    search s.val rest.length u.val (seen.map Fin.val) (greenCount s u rest) = true := by
  induction rest generalizing u seen with
  | nil =>
    apply List.contains_iff_mem.mpr
    exact choices_complete u s hclose
  | cons v tail ih =>
    rcases List.nodup_cons.mp hn with ⟨hv, htail⟩
    rcases hclose with ⟨huv, hclose⟩
    have hcost : greenCost u v ≤ greenCost u v + greenCount s v tail := by omega
    have hnext : ∀ w ∈ tail, w ∉ v :: seen := by
      intro w hw
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hv (h ▸ hw), hfresh w (List.mem_cons_of_mem v hw)⟩
    simp only [List.length_cons, greenCount, search, List.any_eq_true]
    refine ⟨(v.val, greenCost u v), choices_complete u v huv, ?_⟩
    have hnot : v.val ∉ seen.map Fin.val := by
      intro hm
      obtain ⟨w, hw, hvw⟩ := List.mem_map.mp hm
      exact hfresh v List.mem_cons_self ((Fin.ext hvw : w = v) ▸ hw)
    have hbranch : (!(seen.map Fin.val).contains v.val && (greenCost u v).ble
        (greenCost u v + greenCount s v tail)) = true := by
      simp [hnot, hcost]
    rw [if_pos hbranch, Nat.add_sub_cancel_left]
    exact ih v (v :: seen) htail hnext hclose

private theorem no_small_budget :
    ∀ s : V, search s.val 9 s.val [s.val] 1 = false ∧
      search s.val 9 s.val [s.val] 2 = false ∧ search s.val 9 s.val [s.val] 3 = false := by
  decide +kernel

theorem no_intermediate_green_count {s : V} {rest : List V}
    (h : IsHamiltonOrder s rest) :
    greenCount s s rest = 0 ∨ 4 ≤ greenCount s s rest := by
  rcases h with ⟨hlen, hn, hc⟩
  rcases List.nodup_cons.mp hn with ⟨hhead, htail⟩
  have hfresh : ∀ v ∈ rest, v ∉ [s] := by
    intro v hv
    simpa using (show v ≠ s from fun he => hhead (he ▸ hv))
  have ha := search_complete s s [s] rest htail hfresh hc
  simp only [hlen, List.map_cons, List.map_nil] at ha
  have hs := no_small_budget s
  by_contra hh
  have hm : greenCount s s rest = 1 ∨
      greenCount s s rest = 2 ∨ greenCount s s rest = 3 := by omega
  rcases hm with h1 | h2 | h3
  · rw [h1, hs.1] at ha
    cases ha
  · rw [h2, hs.2.1] at ha
    cases ha
  · rw [h3, hs.2.2] at ha
    cases ha

private theorem red_of_no_green {s u : V} {rest : List V}
    (h : closes graph s u rest) (hz : greenCount s u rest = 0) :
    closes red s u rest := by
  have redEdge (a b : V) (hab : graph.Adj a b) (hzero : greenCost a b = 0) :
      red.Adj a b := by
    rcases hab with hr | hg
    · exact hr
    · simp [greenCost, hg] at hzero
  induction rest generalizing u with
  | nil => exact redEdge u s h hz
  | cons v tail ih =>
    rcases h with ⟨huv, htail⟩
    change greenCost u v + greenCount s v tail = 0 at hz
    exact ⟨redEdge u v huv (by omega), ih htail (by omega)⟩

/-- Every Hamilton order using an edge outside the red cycle uses at least four green edges. -/
theorem second_cycle_uses_at_least_four {s : V} {rest : List V}
    (h : IsHamiltonOrder s rest) (hsecond : ¬ closes red s s rest) :
    4 ≤ greenCount s s rest :=
  (no_intermediate_green_count h).resolve_left (fun hz => hsecond (red_of_no_green h.2.2 hz))

/-- The specified alternative cycle attains the lower bound. -/
theorem four_green_witness :
    IsHamiltonOrder 0 [1, 2, 3, 7, 6, 4, 5, 9, 8] ∧
    ¬ closes red 0 0 [1, 2, 3, 7, 6, 4, 5, 9, 8] ∧
    greenCount 0 0 [1, 2, 3, 7, 6, 4, 5, 9, 8] = 4 := by
  unfold IsHamiltonOrder
  decide

/-- The count of green edges in a walk. For a cycle these edges are distinct. -/
def greensUsed {a b : V} (p : graph.Walk a b) : ℕ :=
  (p.edges.filter fun e => decide (e ∈ green.edgeSet)).length

private theorem greensUsed_cons {a b c : V} (h : graph.Adj a b) (p : graph.Walk b c) :
    greensUsed (.cons h p) = greenCost a b + greensUsed p := by
  simp only [greensUsed, Walk.edges_cons, List.filter_cons, mem_edgeSet]
  by_cases hg : green.Adj a b <;> simp [greenCost, hg, Nat.add_comm]

private theorem support_eq_cons {a b : V} (p : graph.Walk a b) :
    p.support = a :: p.support.tail := by
  cases p <;> rfl

private theorem closes_walk {a b s : V} (p : graph.Walk a b) (hc : graph.Adj b s) :
    closes graph s a p.support.tail := by
  induction p with
  | nil => exact hc
  | @cons x y z h p ih =>
    change closes graph s x p.support
    rw [support_eq_cons p]
    exact ⟨h, ih hc⟩

private theorem greenCount_walk {a b : V} (s : V) (p : graph.Walk a b) :
    greenCount s a p.support.tail = greensUsed p + greenCost b s := by
  induction p with
  | nil => simp [greenCount, greensUsed]
  | @cons x y z h p ih =>
    change greenCount s x p.support = greensUsed (.cons h p) + greenCost z s
    rw [support_eq_cons p, greenCount, ih, greensUsed_cons, Nat.add_assoc]

private theorem hamiltonian_walk_no_intermediate_count {a : V} (p : graph.Walk a a)
    (hp : p.IsHamiltonianCycle) : greensUsed p = 0 ∨ 4 ≤ greensUsed p := by
  cases p with
  | nil => exact (hp.isCycle.not_nil (by simp)).elim
  | @cons _ b _ h q =>
    have hq : q.IsHamiltonian :=
      (Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mp hp).2
    have ho : IsHamiltonOrder b q.support.tail := by
      refine ⟨?_, ?_, closes_walk q h⟩
      · simpa [Walk.length_support] using hq.length_eq
      · rw [← support_eq_cons q]
        exact hq.isPath.support_nodup
    have hg := no_intermediate_green_count ho
    rw [greensUsed_cons]
    simpa only [greenCount_walk, Nat.add_comm] using hg

private theorem red_edges_of_zero {a : V} (p : graph.Walk a a)
    (hp : p.IsHamiltonianCycle) (hz : greensUsed p = 0) :
    p.edges.toFinset = red.edgeFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    have hem := List.mem_toFinset.mp he
    have heg := p.edges_subset_edgeSet hem
    rw [graph, edgeSet_sup] at heg
    rcases heg with hr | hg
    · exact mem_edgeFinset.mpr hr
    · have hegreen : e ∈ p.edges.filter (fun f => decide (f ∈ green.edgeSet)) :=
        List.mem_filter.mpr ⟨hem, decide_eq_true hg⟩
      have hpos := List.length_pos_of_mem hegreen
      exact (Nat.ne_of_gt hpos hz).elim
  · rw [List.toFinset_card_of_nodup hp.isCycle.isTrail.edges_nodup, Walk.length_edges]
    rw [show red.edgeFinset.card = 10 by decide, hp.length_eq]
    decide

/-- Every Hamilton cycle with an edge set different from the red cycle uses at least four green edges. -/
theorem second_hamiltonian_walk_uses_at_least_four {a : V} (p : graph.Walk a a)
    (hp : p.IsHamiltonianCycle) (hsecond : p.edges.toFinset ≠ red.edgeFinset) :
    4 ≤ greensUsed p :=
  (hamiltonian_walk_no_intermediate_count p hp).resolve_left
    (fun hz => hsecond (red_edges_of_zero p hp hz))

/-- The cycle `0,1,2,3,7,6,4,5,9,8,0` as a walk in the union. -/
def alternateWalk : graph.Walk 0 0 :=
  .cons (v := 1) (by decide) <|
  .cons (v := 2) (by decide) <|
  .cons (v := 3) (by decide) <|
  .cons (v := 7) (by decide) <|
  .cons (v := 6) (by decide) <|
  .cons (v := 4) (by decide) <|
  .cons (v := 5) (by decide) <|
  .cons (v := 9) (by decide) <|
  .cons (v := 8) (by decide) <|
  .cons (by decide) .nil

theorem alternateWalk_uses_four :
    alternateWalk.IsHamiltonianCycle ∧
    alternateWalk.edges.toFinset ≠ red.edgeFinset ∧ greensUsed alternateWalk = 4 := by
  refine ⟨?_, by decide, by decide⟩
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  constructor
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    decide
  · decide

end SheehanTen

#print axioms SheehanTen.no_intermediate_green_count
#print axioms SheehanTen.second_cycle_uses_at_least_four
#print axioms SheehanTen.four_green_witness
#print axioms SheehanTen.second_hamiltonian_walk_uses_at_least_four
#print axioms SheehanTen.alternateWalk_uses_four
