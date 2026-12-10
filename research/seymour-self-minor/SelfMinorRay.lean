import OMAStatements.S_opg_seymours_self_minor_conjecture
import Mathlib

/-!
# Iterating proper self-minor models and classifying models of the one-way ray

The branch sets of a self-minor model compose by union. Properness of the
composite is equivalent to properness of at least one factor, using the three
alternatives in the catalog definition. A model omitting a vertex can be
iterated to omit an arbitrarily large finite set.

On the one-way ray the used vertices of each shifted model form a tail.
Subtracting consecutive tails identifies every branch as a nonempty finite
interval. Conversely any such sequence of adjacent intervals gives a model.
In particular the omitted sets are exactly the finite initial segments.
-/


open OMA.S_opg_seymours_self_minor_conjecture

namespace SelfMinorIteration

def comp {V : Type*} (inner outer : V → Set V) (v : V) : Set V :=
  ⋃ x ∈ inner v, outer x

private theorem union_connected {I V : Type*} {H : SimpleGraph I} {G : SimpleGraph V}
    {B : I → Set V} (hH : H.Connected) (hB : ∀ i, (G.induce (B i)).Connected)
    (hEdge : ∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) :
    (G.induce (⋃ i, B i)).Connected := by
  classical
  let H' := G.induce (⋃ i, B i)
  let incl (i : I) : G.induce (B i) →g H' :=
    { toFun := fun x => ⟨x, Set.mem_iUnion.mpr ⟨i, x.property⟩⟩
      map_rel' := fun h => h }
  let rep (i : I) : B i := Classical.choice (hB i).nonempty
  have alongBranch (i : I) (x y : B i) : H'.Reachable (incl i x) (incl i y) :=
    SimpleGraph.Reachable.map (incl i) (hB i x y)
  have alongEdge {i j : I} (h : H.Adj i j) :
      H'.Reachable (incl i (rep i)) (incl j (rep j)) := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hEdge i j h
    have edge : H'.Adj (incl i ⟨x, hx⟩) (incl j ⟨y, hy⟩) := hxy
    exact (alongBranch i (rep i) ⟨x, hx⟩).trans
      (edge.reachable.trans (alongBranch j ⟨y, hy⟩ (rep j)))
  have alongWalk {i j : I} (w : H.Walk i j) :
      H'.Reachable (incl i (rep i)) (incl j (rep j)) := by
    induction w with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h _ ih => exact (alongEdge h).trans ih
  haveI : Nonempty ↥(⋃ i, B i) := hH.nonempty.map (fun i => incl i (rep i))
  refine ⟨?_⟩
  intro x y
  obtain ⟨i, hx⟩ := Set.mem_iUnion.mp x.property
  obtain ⟨j, hy⟩ := Set.mem_iUnion.mp y.property
  obtain ⟨w⟩ := hH i j
  exact (alongBranch i ⟨x, hx⟩ (rep i)).trans
    ((alongWalk w).trans (alongBranch j (rep j) ⟨y, hy⟩))

theorem compose_model {V : Type*} {G : SimpleGraph V} {inner outer : V → Set V}
    (hi : IsSelfMinorModel G inner) (ho : IsSelfMinorModel G outer) :
    IsSelfMinorModel G (comp inner outer) := by
  constructor
  · intro v
    have hUnion : comp inner outer v = ⋃ i : inner v, outer i := by
      ext x
      simp [comp]
    rw [hUnion]
    exact union_connected (hi.1 v) (fun i => ho.1 i) (fun i j h => ho.2.2 i j h)
  constructor
  · intro u v huv
    apply Set.disjoint_left.mpr
    intro w hu hv
    obtain ⟨x, hx, hwx⟩ : ∃ x ∈ inner u, w ∈ outer x := by
      simpa [comp] using hu
    obtain ⟨y, hy, hwy⟩ : ∃ y ∈ inner v, w ∈ outer y := by
      simpa [comp] using hv
    have hne : x ≠ y := by
      rintro rfl
      exact (Set.disjoint_left.mp (hi.2.1 huv)) hx hy
    exact (Set.disjoint_left.mp (ho.2.1 hne)) hwx hwy
  · intro u v huv
    obtain ⟨x, hx, y, hy, hxy⟩ := hi.2.2 u v huv
    obtain ⟨a, ha, b, hb, hab⟩ := ho.2.2 x y hxy
    exact ⟨a, by simpa [comp] using (show ∃ x ∈ inner u, a ∈ outer x from ⟨x, hx, ha⟩),
      b, by simpa [comp] using (show ∃ y ∈ inner v, b ∈ outer y from ⟨y, hy, hb⟩), hab⟩

theorem support_connected {V : Type*} {G : SimpleGraph V} {B : V → Set V}
    (hG : G.Connected) (hm : IsSelfMinorModel G B) :
    (G.induce (⋃ v, B v)).Connected :=
  union_connected hG hm.1 hm.2.2

theorem support_infinite {V : Type*} [Infinite V] {G : SimpleGraph V} {B : V → Set V}
    (hm : IsSelfMinorModel G B) : (⋃ v, B v).Infinite := by
  classical
  let rep (v : V) : B v := Classical.choice (hm.1 v).nonempty
  let f (v : V) : ↥(⋃ v, B v) := ⟨rep v, Set.mem_iUnion.mpr ⟨v, (rep v).property⟩⟩
  have hf : Function.Injective f := by
    intro u v heq
    by_contra huv
    have he : (rep u : V) = (rep v : V) := congrArg Subtype.val heq
    exact (Set.disjoint_left.mp (hm.2.1 huv)) (rep u).property
      (he.symm ▸ (rep v).property)
  exact Set.infinite_coe_iff.mp (Infinite.of_injective f hf)

end SelfMinorIteration

namespace SelfMinorIteration

open OMA.S_opg_seymours_self_minor_conjecture

variable {V : Type*} {G : SimpleGraph V} {inner outer : V → Set V}

private theorem comp_mem {v z : V} :
    z ∈ comp inner outer v ↔ ∃ x ∈ inner v, z ∈ outer x := by
  simp [comp]

private theorem branch_nonempty {B : V → Set V}
    (h : IsSelfMinorModel G B) (v : V) : (B v).Nonempty := by
  obtain ⟨x⟩ := (h.1 v).nonempty
  exact ⟨x.val, x.property⟩

private theorem not_proper_conditions {B : V → Set V} :
    ¬ IsProperModel G B ↔
      (∀ z, ∃ v, z ∈ B v) ∧
      (∀ v, (B v).Subsingleton) ∧
      (∀ u v x y, u ≠ v → x ∈ B u → y ∈ B v → G.Adj x y → G.Adj u v) := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro z
      by_contra hn
      exact h (Or.inl ⟨z, fun v hz => hn ⟨v, hz⟩⟩)
    · intro v x hx y hy
      by_contra hxy
      exact h (Or.inr (Or.inl ⟨v, x, hx, y, hy, hxy⟩))
    · intro u v x y huv hx hy hadj
      by_contra hn
      exact h (Or.inr (Or.inr ⟨u, v, x, y, huv, hn, hx, hy, hadj⟩))
  · rintro ⟨cover, small, reflect⟩ (⟨z, hz⟩ | ⟨v, x, hx, y, hy, hxy⟩ |
        ⟨u, v, x, y, huv, hn, hx, hy, hadj⟩)
    · obtain ⟨v, h⟩ := cover z
      exact hz v h
    · exact hxy (small v hx hy)
    · exact hn (reflect u v x y huv hx hy hadj)

theorem proper_comp_iff (hi : IsSelfMinorModel G inner)
    (ho : IsSelfMinorModel G outer) :
    IsProperModel G (comp inner outer) ↔
      IsProperModel G inner ∨ IsProperModel G outer := by
  classical
  have outer_disjoint {x y z : V} (hx : z ∈ outer x) (hy : z ∈ outer y) : x = y := by
    by_contra hxy
    exact Set.disjoint_left.mp (ho.2.1 hxy) hx hy
  have inner_disjoint {x u v : V} (hu : x ∈ inner u) (hv : x ∈ inner v) : u = v := by
    by_contra huv
    exact Set.disjoint_left.mp (hi.2.1 huv) hu hv
  have hn : ¬ IsProperModel G (comp inner outer) ↔
      ¬ IsProperModel G inner ∧ ¬ IsProperModel G outer := by
    simp only [not_proper_conditions]
    constructor
    · rintro ⟨cover, small, reflect⟩
      have ci (x : V) : ∃ u, x ∈ inner u := by
        obtain ⟨z, hz⟩ := branch_nonempty ho x
        obtain ⟨u, hu⟩ := cover z
        obtain ⟨y, hy, hzy⟩ := comp_mem.mp hu
        exact ⟨u, (outer_disjoint hz hzy).symm ▸ hy⟩
      have si (u : V) : (inner u).Subsingleton := by
        intro x hx y hy
        obtain ⟨z, hz⟩ := branch_nonempty ho x
        obtain ⟨w, hw⟩ := branch_nonempty ho y
        have hzw := small u (comp_mem.mpr ⟨x, hx, hz⟩) (comp_mem.mpr ⟨y, hy, hw⟩)
        exact outer_disjoint hz (hzw.symm ▸ hw)
      refine ⟨⟨ci, si, ?_⟩, ?_, ?_, ?_⟩
      · intro u v x y huv hx hy hadj
        obtain ⟨z, hz, w, hw, he⟩ := ho.2.2 x y hadj
        exact reflect u v z w huv (comp_mem.mpr ⟨x, hx, hz⟩) (comp_mem.mpr ⟨y, hy, hw⟩) he
      · intro z
        obtain ⟨u, hu⟩ := cover z
        obtain ⟨x, _, hx⟩ := comp_mem.mp hu
        exact ⟨x, hx⟩
      · intro x z hz w hw
        obtain ⟨u, hx⟩ := ci x
        exact small u (comp_mem.mpr ⟨x, hx, hz⟩) (comp_mem.mpr ⟨x, hx, hw⟩)
      · intro x y z w hxy hz hw he
        obtain ⟨u, hx⟩ := ci x
        obtain ⟨v, hy⟩ := ci y
        have huv : u ≠ v := fun h => hxy (si u hx (h.symm ▸ hy))
        have hadj := reflect u v z w huv (comp_mem.mpr ⟨x, hx, hz⟩)
          (comp_mem.mpr ⟨y, hy, hw⟩) he
        obtain ⟨a, ha, b, hb, hab⟩ := hi.2.2 u v hadj
        rwa [si u ha hx, si v hb hy] at hab
    · rintro ⟨⟨ci, si, ri⟩, co, so, ro⟩
      refine ⟨?_, ?_, ?_⟩
      · intro z
        obtain ⟨x, hz⟩ := co z
        obtain ⟨u, hx⟩ := ci x
        exact ⟨u, comp_mem.mpr ⟨x, hx, hz⟩⟩
      · intro u z hz w hw
        obtain ⟨x, hx, hz⟩ := comp_mem.mp hz
        obtain ⟨y, hy, hw⟩ := comp_mem.mp hw
        exact so x hz ((si u hx hy).symm ▸ hw)
      · intro u v z w huv hz hw he
        obtain ⟨x, hx, hz⟩ := comp_mem.mp hz
        obtain ⟨y, hy, hw⟩ := comp_mem.mp hw
        have hxy : x ≠ y := fun h => huv (inner_disjoint hx (h.symm ▸ hy))
        exact ri u v x y huv hx hy (ro x y z w hxy hz hw he)
  constructor
  · intro hc
    by_contra h
    exact (hn.mpr ⟨fun hp => h (Or.inl hp), fun hp => h (Or.inr hp)⟩) hc
  · intro h
    by_contra hc
    obtain ⟨hni, hno⟩ := hn.mp hc
    exact h.elim hni hno

end SelfMinorIteration

open OMA.S_opg_seymours_self_minor_conjecture

namespace SelfMinorIteration

/-- Iterating one model which deletes a vertex yields models deleting arbitrarily
many vertices. No local finiteness or countability is needed. -/
theorem arbitrarily_many_omissions {V : Type*} {G : SimpleGraph V} {B : V → Set V}
    (hm : IsSelfMinorModel G B) (hmiss : ∃ w, ∀ v, w ∉ B v) (k : ℕ) :
    ∃ (C : V → Set V) (A : Finset V), IsSelfMinorModel G C ∧ A.card = k ∧
      ∀ w ∈ A, ∀ v, w ∉ C v := by
  classical
  obtain ⟨w, hw⟩ := hmiss
  have hnon (v : V) : (B v).Nonempty :=
    let z := (hm.1 v).nonempty.some
    ⟨z.1, z.2⟩
  let f : V → V := fun v => (hnon v).choose
  have hf (v : V) : f v ∈ B v := (hnon v).choose_spec
  have hinj : Function.Injective f := by
    intro u v huv
    by_contra hne
    exact Set.disjoint_left.mp (hm.2.1 hne) (hf u) (huv ▸ hf v)
  induction k with
  | zero => exact ⟨B,∅,hm,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨C,A,hC,hcard,hA⟩ := ih
    have hwA : w ∉ A.image f := by
      intro h
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
      exact hw u (hf u)
    refine ⟨comp C B,insert w (A.image f),compose_model hC hm,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hwA, Finset.card_image_of_injective _ hinj,hcard]
    · intro z hz v hzv
      obtain ⟨t, ht, hzt⟩ : ∃ t ∈ C v, z ∈ B t := by simpa [comp] using hzv
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact hw t hzt
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
        have hne : u ≠ t := fun eq => hA u hu v (eq ▸ ht)
        exact Set.disjoint_left.mp (hm.2.1 hne) (hf u) hzt

end SelfMinorIteration

namespace SelfMinorIteration

/-- The one-way infinite path, with vertices numbered from zero. -/
def natRay : SimpleGraph ℕ where
  Adj a b := b = a + 1 ∨ a = b + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by omega⟩

theorem natRay_adj_iff {a b : ℕ} :
    natRay.Adj a b ↔ b = a + 1 ∨ a = b + 1 := Iff.rfl

theorem natRay_shift_adj (k : ℕ) {a b : ℕ} (h : natRay.Adj a b) :
    natRay.Adj (a + k) (b + k) := by
  rw [natRay_adj_iff] at h ⊢
  omega

theorem natRay_connected : natRay.Connected := by
  have root (a : ℕ) : natRay.Reachable 0 a := by
    induction a with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ a ha =>
      exact ha.trans (natRay_adj_iff.mpr (Or.inl rfl)).reachable
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨0, root⟩

private theorem natRay_walk_mem_of_between {S : Set ℕ} {a b : S}
    (p : (natRay.induce S).Walk a b) (n : ℕ) (ha : a.val ≤ n)
    (hb : n ≤ b.val) : n ∈ S := by
  induction p with
  | @nil a =>
    obtain rfl : n = a.val := Nat.le_antisymm hb ha
    exact a.property
  | @cons a c b e p ih =>
    by_cases heq : n = a.val
    · simpa only [heq] using a.property
    · have hadj : natRay.Adj a.val c.val := e
      have hadj' := natRay_adj_iff.mp hadj
      exact ih (by omega) hb

theorem natRay_connected_infinite_eq_Ici {S : Set ℕ}
    (hC : (natRay.induce S).Connected) (hI : S.Infinite) :
    ∃ k : ℕ, S = Set.Ici k := by
  classical
  have hne : ∃ k : ℕ, k ∈ S := hI.nonempty
  let k := Nat.find hne
  refine ⟨k, Set.ext fun n => ⟨fun hn => Nat.find_min' hne hn, fun hn => ?_⟩⟩
  obtain ⟨m, hm, hnm⟩ : ∃ m ∈ S, n ≤ m := by
    by_contra h
    apply hI ((Set.finite_Iio n).subset ?_)
    intro m hm
    by_contra hmn
    exact h ⟨m, hm, by simpa using hmn⟩
  obtain ⟨p⟩ := hC.preconnected ⟨k, Nat.find_spec hne⟩ ⟨m, hm⟩
  exact natRay_walk_mem_of_between p n hn hnm

theorem natRay_Ico_connected {a b : ℕ} (h : a < b) :
    (natRay.induce (Set.Ico a b)).Connected := by
  let v : Set.Ico a b := ⟨a, le_rfl, h⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨v, ?_⟩
  have step (n : ℕ) (hn : a + n < b) :
      (natRay.induce (Set.Ico a b)).Reachable v
        ⟨a + n, Nat.le_add_right a n, hn⟩ := by
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      change natRay.Adj (a + n) (a + (n + 1))
      exact natRay_adj_iff.mpr (Or.inl (by omega))
  intro w
  obtain ⟨w, hw₁, hw₂⟩ := w
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hw₁
  exact step n hw₂

end SelfMinorIteration

open OMA.S_opg_seymours_self_minor_conjecture

namespace SelfMinorIteration

/-- The vertices used by any self-minor model of the one-way ray form a tail. -/
theorem ray_model_support_tail {B : ℕ → Set ℕ} (hm : IsSelfMinorModel natRay B) :
    ∃ j : ℕ, (⋃ v, B v) = Set.Ici j :=
  natRay_connected_infinite_eq_Ici (support_connected natRay_connected hm) (support_infinite hm)

/-- A tail beginning at k is realized by shifting every vertex forward k places. -/
theorem ray_shift (k : ℕ) :
    IsSelfMinorModel natRay (fun v => {v+k}) ∧
      (⋃ v : ℕ, ({v+k} : Set ℕ)) = Set.Ici k := by
  constructor
  · refine ⟨fun v => ?_,?_,?_⟩
    · exact SimpleGraph.Connected.of_subsingleton
    · intro u v hne
      exact Set.disjoint_left.mpr (by rintro x (rfl : x=u+k) (h : u+k=v+k); exact hne (Nat.add_right_cancel h))
    · intro u v huv
      exact ⟨u+k,rfl,v+k,rfl,natRay_shift_adj k huv⟩
  · ext x
    simp only [Set.mem_iUnion,Set.mem_singleton_iff,Set.mem_Ici]
    constructor
    · rintro ⟨v,rfl⟩
      omega
    · exact fun hx => ⟨x-k,by omega⟩

/-- The sets omitted by self-minor models of the one-way ray are exactly its
finite initial segments. The empty initial segment occurs for the identity. -/
theorem ray_omitted_iff (A : Set ℕ) :
    (∃ B : ℕ → Set ℕ, IsSelfMinorModel natRay B ∧ A = (⋃ v, B v)ᶜ) ↔
      ∃ k : ℕ, A = Set.Iio k := by
  constructor
  · rintro ⟨B,hm,rfl⟩
    obtain ⟨k,hk⟩ := ray_model_support_tail hm
    exact ⟨k, by rw [hk, Set.compl_Ici]⟩
  · rintro ⟨k,rfl⟩
    exact ⟨_,(ray_shift k).1,by rw [(ray_shift k).2,Set.compl_Ici]⟩

end SelfMinorIteration

open OMA.S_opg_seymours_self_minor_conjecture

namespace SelfMinorIteration

/-- All self-minor models of the one-way ray are partitions of a tail into
successive nonempty finite intervals, in their natural order. -/
theorem ray_model_iff_intervals (B : ℕ → Set ℕ) :
    IsSelfMinorModel natRay B ↔
      ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k, B k = Set.Ico (f k) (f (k+1)) := by
  classical
  constructor
  · intro hm
    have shifted (k : ℕ) : IsSelfMinorModel natRay (fun i => B (i+k)) := by
      refine ⟨fun i => hm.1 _,?_,fun u v h => hm.2.2 _ _ (natRay_shift_adj k h)⟩
      intro i j hij
      exact hm.2.1 (fun eq => hij (Nat.add_right_cancel eq))
    choose f hf using fun k => ray_model_support_tail (shifted k)
    have htail (k x : ℕ) : f k ≤ x ↔ ∃ i : ℕ, x ∈ B (i+k) := by
      change x ∈ Set.Ici (f k) ↔ _
      rw [← hf k]
      exact Set.mem_iUnion
    have hblock (k : ℕ) : B k = Set.Ico (f k) (f (k+1)) := by
      ext x
      constructor
      · intro hx
        refine ⟨(htail k x).2 ⟨0,by simpa using hx⟩,?_⟩
        by_contra! h
        obtain ⟨i,hi⟩ := (htail (k+1) x).1 h
        exact Set.disjoint_left.mp (hm.2.1 (show k ≠ i+(k+1) by omega)) hx hi
      · rintro ⟨ha,hb⟩
        obtain ⟨i,hi⟩ := (htail k x).1 ha
        cases i with
        | zero => simpa using hi
        | succ j =>
          have heq : j+(k+1)=j.succ+k := by omega
          have hnext := (htail (k+1) x).2 ⟨j,heq.symm ▸ hi⟩
          omega
    refine ⟨f,strictMono_nat_of_lt_succ fun k => ?_,hblock⟩
    obtain ⟨⟨x,hx⟩⟩ := (hm.1 k).nonempty
    rw [hblock k] at hx
    exact hx.1.trans_lt hx.2
  · rintro ⟨f,hf,hB⟩
    have sep {u v : ℕ} (h : u < v) : f (u+1) ≤ f v := hf.monotone h
    have edge (u : ℕ) : ∃ x ∈ B u, ∃ y ∈ B (u+1), natRay.Adj x y := by
      have h₁ : f u < f (u+1) := hf (Nat.lt_succ_self u)
      have h₂ : f (u+1) < f ((u+1)+1) := hf (Nat.lt_succ_self (u+1))
      refine ⟨f (u+1)-1,?_,f (u+1),?_,natRay_adj_iff.mpr (Or.inl (by omega))⟩
      · rw [hB]; exact ⟨by omega,by omega⟩
      · rw [hB]; exact ⟨le_rfl,h₂⟩
    refine ⟨fun k => ?_,?_,?_⟩
    · rw [hB]
      exact natRay_Ico_connected (hf (Nat.lt_succ_self k))
    · intro u v hne
      apply Set.disjoint_left.mpr
      intro x hu hv
      rw [hB u] at hu
      rw [hB v] at hv
      obtain ⟨hu₁,hu₂⟩ := hu
      obtain ⟨hv₁,hv₂⟩ := hv
      rcases lt_or_gt_of_ne hne with h | h
      · exact (not_lt_of_ge (le_trans (sep h) hv₁)) hu₂
      · exact (not_lt_of_ge (le_trans (sep h) hu₁)) hv₂
    · intro u v h
      rcases natRay_adj_iff.mp h with rfl | rfl
      · exact edge u
      · obtain ⟨x,hx,y,hy,hxy⟩ := edge v
        exact ⟨y,hy,x,hx,hxy.symm⟩

/-- On the ray even a proper self-minor can omit only finitely many vertices. -/
theorem ray_finitely_many_omissions {B : ℕ → Set ℕ} (hm : IsSelfMinorModel natRay B) :
    (⋃ v, B v)ᶜ.Finite := by
  obtain ⟨k,hk⟩ := ray_model_support_tail hm
  rw [hk, Set.compl_Ici]
  exact Set.finite_Iio k

end SelfMinorIteration
