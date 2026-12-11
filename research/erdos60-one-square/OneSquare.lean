import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R4
import Mathlib
/-!
# Adding one vertex and counting the new four-cycles

Uses @i-qedaudit's codegree identity in the upstream R4 reduction of the
two-copy variant of Erdős 60 (receipt 36003). The convention for isomorphic
subgraphs in edge_ceiling also follows R4.

The specialization to a star is motivated by He, Ma and Yang's splitting
construction and Lemma 2.1 of Howe, Huffman, Kohlmeyer and Kruer,
https://hexagonmath.org/pdf/2611.00751v1. Here the old graph need not be a
polarity graph. The formula includes the correction for triangular edges.

The final theorem is conditional. It does not supply an infinite family
with the required upper bound on the extremal number.
-/

open SimpleGraph Finset
open OMA.R_Erdos60_erdos_60_variants_two_copies_R4
open scoped Classical
noncomputable section

namespace OneSquare
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def extend (S : Finset V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some y => y ∈ S
    | some x, none => x ∈ S
    | some x, some y => G.Adj x y
  symm := by
    constructor
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact (show G.Adj x y from h).symm
  loopless := by
    constructor
    rintro (_ | x)
    · exact id
    · exact G.loopless.irrefl x

instance decExtend (S : Finset V) : DecidableRel (extend G S).Adj
  | none, none => isFalse id
  | none, some y => inferInstanceAs (Decidable (y ∈ S))
  | some x, none => inferInstanceAs (Decidable (x ∈ S))
  | some x, some y => inferInstanceAs (Decidable (G.Adj x y))

def c (x y : V) : ℕ := ∑ z : V, if G.Adj x z ∧ G.Adj y z then 1 else 0

def score (x y : V) : ℕ := if y ≠ x then (c G x y).choose 2 else 0

omit [DecidableEq V] in
theorem c_eq (x y : V) : c G x y = Fintype.card (G.commonNeighbors x y) := by
  rw [c, sum_boole, Fintype.card_subtype]
  rfl

theorem energy : 4 * G.copyCount (cycleGraph 4) = ∑ x : V, ∑ y : V, score G x y := by
  rw [count_codegrees]
  refine sum_congr rfl fun x _ => ?_
  simp only [score, c_eq, ← sum_filter]
  exact (sum_subtype (univ.filter (· ≠ x)) (by simp)
    (fun y => (Fintype.card (G.commonNeighbors x y)).choose 2)).symm

omit [DecidableEq V] in
theorem degree_sum (x : V) : G.degree x = ∑ y : V, if G.Adj x y then 1 else 0 := by
  rw [sum_boole, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp

theorem edge_gain (S : Finset V) :
    (extend G S).edgeFinset.card = G.edgeFinset.card + S.card := by
  have h := (extend G S).sum_degrees_eq_twice_card_edges
  have h0 : (extend G S).degree none = S.card := by
    rw [degree_sum, Fintype.sum_option]
    change (if False then 1 else 0) + (∑ i : V, if i ∈ S then 1 else 0) = _
    simp
  have h1 (x : V) : (extend G S).degree (some x) =
      (if x ∈ S then 1 else 0) + G.degree x := by
    rw [degree_sum, Fintype.sum_option, degree_sum]
    rfl
  rw [Fintype.sum_option, h0] at h
  simp_rw [h1] at h
  rw [sum_add_distrib, sum_boole, G.sum_degrees_eq_twice_card_edges] at h
  simp at h
  omega

def cross (x y : V) : ℕ := if y ≠ x then c G x y else 0

def hits (S : Finset V) (z : V) : ℕ := (S.filter fun x => G.Adj x z).card

omit [Fintype V] in
theorem ordered (U : Finset V) :
    (∑ x ∈ U, ∑ y ∈ U, if y ≠ x then 1 else 0 : ℕ) = 2 * U.card.choose 2 := by
  rw [twice_choose]
  calc
    _ = ∑ _x ∈ U, (U.card - 1) := by
      refine sum_congr rfl fun x hx => ?_
      rw [sum_boole, Nat.cast_id, filter_ne', card_erase_of_mem hx]
    _ = _ := by simp

theorem wedge (S : Finset V) :
    (∑ x ∈ S, ∑ y ∈ S, cross G x y) = 2 * ∑ z : V, (hits G S z).choose 2 := by
  have aux (x y : V) : cross G x y =
      ∑ z : V, if G.Adj x z then (if G.Adj y z then (if y ≠ x then 1 else 0) else 0)
        else 0 := by
    unfold cross c
    rw [ite_sum_zero]
    refine sum_congr rfl fun z _ => ?_
    split_ifs <;> simp_all
  simp_rw [aux]
  simp_rw [sum_comm (s := S) (t := (univ : Finset V))]
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  unfold hits
  rw [← ordered]
  simp only [sum_filter, ite_sum_zero]

theorem old_score (S : Finset V) (x y : V) :
    score (extend G S) (some x) (some y) = score G x y +
      if x ∈ S then (if y ∈ S then cross G x y else 0) else 0 := by
  have h : c (extend G S) (some x) (some y) =
      (if x ∈ S ∧ y ∈ S then 1 else 0) + c G x y := by
    rw [c, Fintype.sum_option]
    rfl
  rw [score, h, score, cross]
  by_cases e : y = x
  · simp [e]
  by_cases a : x ∈ S <;> by_cases b : y ∈ S <;>
    simp [e, a, b, Nat.add_comm 1, Nat.choose_succ_succ]
  omega

theorem new_score (S : Finset V) (x : V) :
    score (extend G S) none (some x) = (hits G S x).choose 2 := by
  have h : c (extend G S) none (some x) = hits G S x := by
    rw [c, Fintype.sum_option]
    change (if False ∧ x ∈ S then 1 else 0) +
      (∑ z : V, if z ∈ S ∧ G.Adj x z then 1 else 0) = _
    rw [sum_boole, Nat.cast_id]
    simp only [false_and, if_false, zero_add, hits]
    congr 1
    ext z
    simp [adj_comm]
  simp [score, h]

theorem score_flip (x y : V) : score G x y = score G y x := by
  have h : c G x y = c G y x := by simp [c, and_comm]
  simp only [score, h, ne_comm]

/-- The new vertex is adjacent precisely to S. Each new four-cycle has
one opposite old vertex z and two distinct neighbors of z in S. -/
theorem copy_gain (S : Finset V) :
    (extend G S).copyCount (cycleGraph 4) =
      G.copyCount (cycleGraph 4) + ∑ z : V, (hits G S z).choose 2 := by
  have h := energy (extend G S)
  have hn (x : V) : score (extend G S) (some x) none = (hits G S x).choose 2 :=
    (score_flip _ _ _).trans (new_score G S x)
  have hz : score (extend G S) none none = 0 := by simp [score]
  have ho : (∑ x : V, ∑ y : V, score (extend G S) (some x) (some y)) =
      4 * G.copyCount (cycleGraph 4) + 2 * ∑ z : V, (hits G S z).choose 2 := by
    simp_rw [old_score, sum_add_distrib]
    rw [energy, ← wedge]
    simp only [← ite_sum_zero, sum_ite_mem, univ_inter]
  simp only [Fintype.sum_option, hz, hn, new_score, sum_add_distrib] at h
  rw [ho] at h
  omega

/-- Twice the increment equals the total codegree on ordered distinct pairs in S. -/
theorem gain_by_pairs (S : Finset V) :
    2 * (extend G S).copyCount (cycleGraph 4) =
      2 * G.copyCount (cycleGraph 4) + ∑ x ∈ S, ∑ y ∈ S, cross G x y := by
  rw [copy_gain, wedge, mul_add]

omit [DecidableEq V] in
theorem c_flip (x y : V) : c G x y = c G y x := by simp [c, and_comm]

theorem at_most_one (h : G.copyCount (cycleGraph 4) = 0)
    {x y : V} (hne : x ≠ y) : c G x y ≤ 1 := by
  have hs := energy G
  rw [h, mul_zero] at hs
  have e : score G x y ≤ 0 := calc
    _ ≤ ∑ z : V, score G x z :=
      single_le_sum (f := fun z => score G x z) (fun _ _ => Nat.zero_le _) (mem_univ y)
    _ ≤ ∑ w : V, ∑ z : V, score G w z :=
      single_le_sum (f := fun w => ∑ z : V, score G w z) (fun _ _ => Nat.zero_le _) (mem_univ x)
    _ = 0 := hs.symm
  rw [score, if_pos hne.symm] at e
  by_contra! he
  exact (not_lt_of_ge e) (Nat.choose_pos he)

/-- Add a vertex joined to u and any subset T of its neighbors. If the old graph
has no four-cycle, pairs in T each have u as their only common neighbor.
The final sum counts triangular edges from u to T, one per extra square. -/
theorem split_count (h : G.copyCount (cycleGraph 4) = 0)
    (u : V) (T : Finset V) (ht : ∀ x ∈ T, G.Adj u x) :
    (extend G (insert u T)).copyCount (cycleGraph 4) =
      T.card.choose 2 + ∑ x ∈ T, c G u x := by
  have hu : u ∉ T := fun hm => (ht u hm).ne rfl
  have hpair (x : V) (hx : x ∈ T) (y : V) (hy : y ∈ T) (hne : x ≠ y) :
      c G x y = 1 := by
    refine le_antisymm (at_most_one G h hne) ?_
    rw [c_eq]
    exact Fintype.card_pos_iff.mpr ⟨⟨u, (ht x hx).symm, (ht y hy).symm⟩⟩
  have row (x : V) (hx : x ∈ T) :
      (∑ y ∈ insert u T, cross G x y) = c G u x + ∑ y ∈ T, if y ≠ x then 1 else 0 := by
    rw [sum_insert hu, cross, if_pos (ht x hx).ne, c_flip G x u]
    congr 1
    refine sum_congr rfl fun y hy => ?_
    by_cases e : x = y
    · simp [e, cross]
    · rw [cross, hpair x hx y hy e]
  have hub : (∑ y ∈ insert u T, cross G u y) = ∑ y ∈ T, c G u y := by
    rw [sum_insert hu, show cross G u u = 0 by simp [cross], zero_add]
    exact sum_congr rfl fun y hy => if_pos (ht y hy).ne.symm
  have e := gain_by_pairs G (insert u T)
  rw [h, sum_insert hu, hub, sum_congr rfl row, sum_add_distrib, ordered] at e
  omega

theorem move_count {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (e : G ≃g H) :
    G.copyCount (cycleGraph 4) = H.copyCount (cycleGraph 4) := by
  let f : (cycleGraph 4).Copy G ≃ (cycleGraph 4).Copy H := {
    toFun := fun p => e.toCopy.comp p
    invFun := fun p => e.symm.toCopy.comp p
    left_inv := by
      intro p
      ext i
      exact e.toEquiv.symm_apply_apply (p i)
    right_inv := by
      intro p
      ext i
      exact e.toEquiv.apply_symm_apply (p i) }
  have h := Nat.card_congr f
  rw [← labelled_eq_natCard, ← labelled_eq_natCard, count_automorphisms,
    count_automorphisms, eight] at h
  omega

/-- The exact subgraph convention in the formal-conjectures statement. -/
def TwoAt (n : ℕ) : Prop :=
  ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
    extremalNumber n (cycleGraph 4) < H.edgeFinset.card →
    2 ≤ {D : H.Subgraph | Nonempty (D.coe ≃g cycleGraph 4)}.ncard

theorem edge_ceiling {n : ℕ} (hc : Fintype.card V = n) (two : TwoAt n)
    (hfew : G.copyCount (cycleGraph 4) ≤ 1) :
    G.edgeFinset.card ≤ extremalNumber n (cycleGraph 4) := by
  let H := G.overFin hc
  let e : G ≃g H := G.overFinIso hc
  rw [e.card_edgeFinset_eq]
  by_contra! high
  have h := two H high
  have flip : {D : H.Subgraph | Nonempty (D.coe ≃g cycleGraph 4)}.ncard =
      H.copyCount (cycleGraph 4) := by
    rw [Set.ncard_eq_toFinset_card', copyCount]
    apply congrArg Finset.card
    ext D
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter_univ]
    exact ⟨fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ => ⟨f.symm⟩⟩
  rw [flip, ← move_count G H e] at h
  omega

theorem critical_bound {n : ℕ} (hc : Fintype.card V + 1 = n) (two : TwoAt n)
    (h : G.copyCount (cycleGraph 4) = 0)
    (u : V) (T : Finset V) (ht : ∀ x ∈ T, G.Adj u x)
    (htwo : T.card = 2) (plain : ∀ x ∈ T, c G u x = 0) :
    G.edgeFinset.card + 3 ≤ extremalNumber n (cycleGraph 4) := by
  have hu : u ∉ T := fun hm => (ht u hm).ne rfl
  have he : (extend G (insert u T)).copyCount (cycleGraph 4) = 1 := by
    rw [split_count G h u T ht, htwo, sum_eq_zero plain]
    decide
  have result := edge_ceiling (extend G (insert u T)) (by simpa using hc) two he.le
  rw [edge_gain, card_insert_of_notMem hu, htwo] at result
  exact result

/-- Even a single old edge gives a two-edge increment with at most one square. -/
theorem increment_two {n : ℕ} (hc : Fintype.card V + 1 = n) (two : TwoAt n)
    (h : G.copyCount (cycleGraph 4) = 0) {u x : V} (hx : G.Adj u x) :
    G.edgeFinset.card + 2 ≤ extremalNumber n (cycleGraph 4) := by
  have ht : ∀ v ∈ ({x} : Finset V), G.Adj u v := by simpa
  have he : (extend G (insert u {x})).copyCount (cycleGraph 4) ≤ 1 := by
    rw [split_count G h u {x} ht, card_singleton, sum_singleton]
    simpa using at_most_one G h hx.ne
  have result := edge_ceiling (extend G (insert u {x})) (by simpa using hc) two he
  rw [edge_gain, card_insert_of_notMem (by simpa using hx.ne : u ∉ ({x} : Finset V)),
    card_singleton] at result
  exact result

/-- At a step with extremal increment at most two, the untriangulated edges
of any old extremizer form a matching if the two-copy conclusion holds. -/
theorem matching {m : ℕ} (hc : Fintype.card V = m) (two : TwoAt (m + 1))
    (h : G.copyCount (cycleGraph 4) = 0)
    (extremal : G.edgeFinset.card = extremalNumber m (cycleGraph 4))
    (step : extremalNumber (m + 1) (cycleGraph 4) ≤ extremalNumber m (cycleGraph 4) + 2)
    {u x y : V} (hx : G.Adj u x) (hy : G.Adj u y)
    (ex : c G u x = 0) (ey : c G u y = 0) : x = y := by
  by_contra ne
  have h3 := critical_bound G (by rw [hc]) two h u {x, y}
    (by simp [hx, hy]) (by simp [ne]) (by simp [ex, ey])
  omega

open Filter

/-- An unbounded family is required. There is no implicit appeal to
a conjectured formula for the extremal number in this implication. -/
theorem disproof_criterion
    (family : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      ∃ (F : SimpleGraph (Fin m)) (inst : DecidableRel F.Adj),
        letI := inst
        F.copyCount (cycleGraph 4) = 0 ∧
        extremalNumber (m + 1) (cycleGraph 4) ≤ F.edgeFinset.card + 2 ∧
        ∃ u x y, x ≠ y ∧ F.Adj u x ∧ F.Adj u y ∧ c F u x = 0 ∧ c F u y = 0) :
    ¬ (type_of% @Erdos60.erdos_60.variants.two_copies) := by
  intro h
  obtain ⟨N, hn⟩ := eventually_atTop.1 (show ∀ᶠ n : ℕ in atTop, TwoAt n from h)
  obtain ⟨m, hm, F, inst, free, small, u, x, y, ne, hx, hy, ex, ey⟩ := family N
  let _ : DecidableRel F.Adj := inst
  have h3 := critical_bound F (by simp) (hn (m + 1) (by omega)) free u {x, y}
    (by simp [hx, hy]) (by simp [ne]) (by simp [ex, ey])
  omega

end OneSquare

