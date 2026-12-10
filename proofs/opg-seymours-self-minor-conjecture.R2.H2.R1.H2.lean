import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R1

/-!
# Every ray with no induced-ray alternative yields a countable clique minor

Follow the last forward neighbor if neighbor indices eventually stay bounded.
Otherwise take disjoint consecutive finite intervals. Each new interval contains
a neighbor of an unbounded-degree vertex from every previous interval.
Reserve the first branch to make the self-minor proper.

The interval connectivity proof is adapted from the imported reduction,
https://github.com/lefttosolve2/open-math-agents/blob/38cf5685cd7306832078cdb6767c91a80caddfed/reductions/opg-seymours-self-minor-conjecture.R2.H2.R1.lean .
The unused-branch argument follows the proof of R1.H1,
https://github.com/lefttosolve2/open-math-agents/blob/38cf5685cd7306832078cdb6767c91a80caddfed/proofs/opg-seymours-self-minor-conjecture.R1.H1.lean .
-/

namespace SeymourRay

/-- A ray with eventually bounded neighbor indices contains an induced ray. -/
theorem induced_of_bounded {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (hr : ∀ n : ℕ, G.Adj (r n) (r (n + 1)))
    (hb : ∃ N : ℕ, ∀ i : ℕ, N ≤ i → ∃ b : ℕ, ∀ j : ℕ, G.Adj (r i) (r j) → j ≤ b) :
    ∃ q : ℕ ↪ V, (∀ n : ℕ, G.Adj (q n) (q (n + 1))) ∧
      (∀ i j : ℕ, i + 1 < j → ¬ G.Adj (q i) (q j)) := by
  classical
  obtain ⟨N, hN⟩ := hb
  have bounded_max (P : ℕ → Prop) (b : ℕ) :
      (∃ k ≤ b, P k) → ∃ k, P k ∧ ∀ j ≤ b, P j → j ≤ k := by
    induction b with
    | zero =>
      rintro ⟨k, hk, hp⟩
      exact ⟨k, hp, fun j hj _ => by omega⟩
    | succ b ih =>
      intro h
      by_cases ht : P (b + 1)
      · exact ⟨b + 1, ht, fun _ hj _ => hj⟩
      · have lower : ∀ j ≤ b + 1, P j → j ≤ b := by
          intro j hj hp
          by_contra! hgt
          have e : j = b + 1 := by omega
          exact ht (e ▸ hp)
        obtain ⟨j, hj, hp⟩ := h
        obtain ⟨k, hk, hm⟩ := ih ⟨j, lower j hj hp, hp⟩
        exact ⟨k, hk, fun z hz hzp => hm z (lower z hz hzp) hzp⟩
  have next (i : {i : ℕ // N ≤ i}) :
      ∃ k : {k : ℕ // N ≤ k}, i.val < k.val ∧ G.Adj (r i.val) (r k.val) ∧
        ∀ j : ℕ, G.Adj (r i.val) (r j) → j ≤ k.val := by
    obtain ⟨b, hb⟩ := hN i.val i.property
    obtain ⟨k, hk, hmax⟩ :=
      bounded_max (fun j => G.Adj (r i.val) (r j)) b
        ⟨i.val + 1, hb _ (hr _), hr _⟩
    have hlt : i.val + 1 ≤ k := hmax _ (hb _ (hr _)) (hr _)
    have hi : i.val < k := by omega
    exact ⟨⟨k, i.property.trans hi.le⟩, hi, hk, fun j hj => hmax j (hb j hj) hj⟩
  let s : ℕ → {i : ℕ // N ≤ i} :=
    Nat.rec ⟨N, le_rfl⟩ fun _ i => (next i).choose
  have step (i : ℕ) := (next (s i)).choose_spec
  have mono : StrictMono (fun i => (s i).val) :=
    strictMono_nat_of_lt_succ fun i => (step i).1
  refine ⟨⟨fun i => r (s i).val, r.injective.comp mono.injective⟩, ?_, ?_⟩
  · exact fun i => (step i).2.1
  · intro i j hij hadj
    exact (not_le_of_gt (mono hij)) ((step i).2.2 _ hadj)


end SeymourRay

namespace SeymourRay

theorem clique_intervals {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (h : ∀ N : ℕ, ∃ i ≥ N, ∀ b : ℕ, ∃ j > b, G.Adj (r i) (r j)) :
    ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ i j, i < j →
        ∃ x ∈ Set.Ico (t i) (t (i + 1)),
          ∃ y ∈ Set.Ico (t j) (t (j + 1)), G.Adj (r x) (r y) := by
  classical
  let Good (i : ℕ) := ∀ b : ℕ, ∃ j > b, G.Adj (r i) (r j)
  have finiteBound (a m : ℕ) :
      ∃ c, ∀ x < m, Good x → ∃ y ∈ Set.Ico a c, G.Adj (r x) (r y) := by
    induction m with
    | zero =>
        exact ⟨a, fun x hx => (Nat.not_lt_zero x hx).elim⟩
    | succ m ih =>
        obtain ⟨c, hc⟩ := ih
        by_cases hm : Good m
        · obtain ⟨y, hay, hy⟩ := hm a
          refine ⟨max c (y + 1), ?_⟩
          intro x hx hg
          by_cases hxm : x < m
          · obtain ⟨z, ⟨haz, hzc⟩, hz⟩ := hc x hxm hg
            exact ⟨z, ⟨haz, lt_of_lt_of_le hzc (le_max_left _ _)⟩, hz⟩
          · have : x = m := by omega
            subst x
            exact ⟨y, ⟨le_of_lt hay, lt_of_lt_of_le (Nat.lt_succ_self y) (le_max_right _ _)⟩, hy⟩
        · exact ⟨c, fun x hx hg => hc x (by
            by_contra hxm
            have : x = m := by omega
            subst x
            exact hm hg) hg⟩
  have step (a : ℕ) :
      ∃ b, a < b ∧ Good b ∧
        ∀ x < a, Good x → ∃ y ∈ Set.Ico a b, G.Adj (r x) (r y) := by
    obtain ⟨c, hc⟩ := finiteBound a a
    obtain ⟨b, hb, hg⟩ := h (max c (a + 1))
    refine ⟨b, lt_of_lt_of_le (Nat.lt_succ_self a) ((le_max_right c (a + 1)).trans hb), hg, ?_⟩
    intro x hx hgₓ
    obtain ⟨y, ⟨hay, hyc⟩, hadj⟩ := hc x hx hgₓ
    exact ⟨y, ⟨hay, lt_of_lt_of_le hyc ((le_max_left c (a + 1)).trans hb)⟩, hadj⟩
  obtain ⟨a, _, ha⟩ := h 0
  let next (a : ℕ) := Classical.choose (step a)
  have hnext (a : ℕ) := Classical.choose_spec (step a)
  let t : ℕ → ℕ := fun n => Nat.rec a (fun _ b => next b) n
  have hsucc (n : ℕ) : t (n + 1) = next (t n) := rfl
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun n => by
    rw [hsucc]
    exact (hnext (t n)).1
  have hgood (n : ℕ) : Good (t n) := by
    cases n with
    | zero => exact ha
    | succ n =>
        rw [hsucc]
        exact (hnext (t n)).2.1
  refine ⟨t, ht, fun i j hij => ⟨t i, ⟨le_rfl, ht (Nat.lt_succ_self i)⟩, ?_⟩⟩
  rw [hsucc j]
  exact (hnext (t j)).2.2 (t i) (ht hij) (hgood i)


end SeymourRay

namespace SeymourRay

/-- The subgraph induced by a nonempty half-open interval of a ray is connected.
Adapted from the R2.H2.R1 reduction, theorem `connected_interval`. -/
theorem interval_connected {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1))) (a b : ℕ) (lt : a < b) :
    (G.induce (r '' Set.Ico a b)).Connected := by
  let S := r '' Set.Ico a b
  let vertex (j : ℕ) (lo : a ≤ j) (hi : j < b) : S := ⟨r j,⟨j,⟨lo,hi⟩,rfl⟩⟩
  have reach (j : ℕ) (lo : a ≤ j) (hi : j < b) :
      (G.induce S).Reachable (vertex a le_rfl lt) (vertex j lo hi) := by
    induction j, lo using Nat.le_induction with
    | base => exact .rfl
    | succ j lower ih =>
      have hi' : j < b := by omega
      have edge : (G.induce S).Adj (vertex j lower hi') (vertex (j+1) (by omega) hi) := ray j
      exact (ih hi').trans edge.reachable
  apply (G.induce S).connected_iff_exists_forall_reachable.mpr
  refine ⟨vertex a le_rfl lt, ?_⟩
  rintro ⟨_,j,⟨lo,hi⟩,rfl⟩
  exact reach j lo hi


end SeymourRay

namespace SeymourRay

/-- A ray contains an induced ray or supports a countable clique minor on finite intervals. -/
theorem ray_dichotomy {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ n, G.Adj (r n) (r (n+1))) :
    (∃ q : ℕ ↪ V, (∀ n, G.Adj (q n) (q (n+1))) ∧
      ∀ i j, i+1<j → ¬G.Adj (q i) (q j)) ∨
    ∃ C : ℕ → Set V, (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty ∧ (C i).Finite) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y := by
  classical
  by_cases bounded : ∃ N : ℕ, ∀ i : ℕ, N ≤ i → ∃ b : ℕ, ∀ j : ℕ, G.Adj (r i) (r j) → j ≤ b
  · exact Or.inl (induced_of_bounded G r ray bounded)
  · right
    push Not at bounded
    obtain ⟨t, inc, cross⟩ := clique_intervals G r (by
      intro N
      obtain ⟨i,hi,h⟩ := bounded N
      exact ⟨i,hi,fun b => by obtain ⟨j,edge,large⟩ := h b; exact ⟨j,large,edge⟩⟩)
    let C (n : ℕ) : Set V := r '' Set.Ico (t n) (t (n+1))
    have between {i j : ℕ} (lt : i < j) : ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y := by
      obtain ⟨x,hx,y,hy,hxy⟩ := cross i j lt
      exact ⟨r x,⟨x,hx,rfl⟩,r y,⟨y,hy,rfl⟩,hxy⟩
    refine ⟨C,?_,?_,?_⟩
    · intro i
      have hlt : t i < t (i+1) := inc (Nat.lt_succ_self i)
      exact ⟨interval_connected G r ray _ _ hlt, ⟨r (t i),t i,⟨le_rfl,hlt⟩,rfl⟩,
        (Set.finite_Ico _ _).image _⟩
    · intro i j hne
      apply Set.disjoint_left.mpr
      rintro v ⟨x,⟨hxi,hix⟩,rfl⟩ ⟨y,⟨hyj,hjy⟩,eq⟩
      have hxy : y = x := r.injective eq
      subst y
      rcases lt_or_gt_of_ne hne with h|h
      · exact (not_lt_of_ge ((inc.monotone (show i+1 ≤ j by omega)).trans hyj)) hix
      · exact (not_lt_of_ge ((inc.monotone (show j+1 ≤ i by omega)).trans hxi)) hjy
    · intro i j hne
      rcases lt_or_gt_of_ne hne with h|h
      · exact between h
      · obtain ⟨y,hy,x,hx,e⟩ := between h
        exact ⟨x,hx,y,hy,e.symm⟩

end SeymourRay

open OMA.S_opg_seymours_self_minor_conjecture

-- Credit: @William7743
theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R1.H2 := by
  intro V _ _ G _ _ ray chords
  obtain ⟨r, hr⟩ := ray
  rcases SeymourRay.ray_dichotomy G r hr with ⟨q, hq, induced⟩ | ⟨C,hconn,hdisj,hadj⟩
  · obtain ⟨a,b,gap,_,edge⟩ := chords q hq
    exact (induced _ _ (gap 0) (edge 0)).elim
  -- The unused clique branch construction follows the upstream proof of R1.H1.
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat V
  refine ⟨fun v => C (ι v + 1), ⟨fun v => (hconn _).1, ?_, ?_⟩, ?_⟩
  · intro u v huv
    apply hdisj
    intro h
    exact huv (hι (by omega))
  · intro u v huv
    apply hadj
    intro h
    exact G.ne_of_adj huv (hι (by omega))
  · left
    obtain ⟨w, hw⟩ := (hconn 0).2.1
    exact ⟨w, fun v hv => Set.disjoint_left.mp (hdisj (show 0 ≠ ι v+1 by omega)) hw hv⟩
