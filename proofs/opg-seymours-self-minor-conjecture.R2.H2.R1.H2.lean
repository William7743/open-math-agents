import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R1

/-!
# The separated-chord step of Seymour's self-minor conjecture

We only need one chord on each ray. Fix a ray r. If all sufficiently
late vertices on r have bounded sets of neighbour indices, repeatedly
jump to the last neighbour on r. This yields a chordless ray.

Thus there are arbitrarily late vertices with arbitrarily late neighbours.
Use these vertices as left endpoints of consecutive finite blocks. Choose
each right endpoint far enough to include a neighbour of every earlier
left endpoint. The resulting connected blocks form a countable clique
minor. Assign them injectively to the vertices of G, leaving block zero
unused. This gives a proper self-minor by vertex deletion.

The connectedness and ascending-chain assumptions in this step are
unnecessary. We use the parent reduction's connected_interval lemma.
-/

namespace RayHubs
open SimpleGraph OMA.S_opg_seymours_self_minor_conjecture

/-- If every ray has a chord, vertices with arbitrarily late neighbours
occur arbitrarily far out on any given ray. -/
theorem unbounded {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (chord : ∀ s : ℕ ↪ V, (∀ i, G.Adj (s i) (s (i+1))) →
      ∃ a b : ℕ, a+1 < b ∧ G.Adj (s a) (s b)) :
    ∀ N : ℕ, ∃ i ≥ N, ∀ M : ℕ, ∃ j ≥ M, G.Adj (r i) (r j) := by
  classical
  intro N
  by_contra! bounded
  have last (i : ℕ) : ∃ j, i < j ∧ (N ≤ i →
      G.Adj (r i) (r j) ∧ ∀ k > j, ¬G.Adj (r i) (r k)) := by
    by_cases hi : N ≤ i
    · obtain ⟨m,hm⟩ := bounded i hi
      let A := (Finset.range m).filter (fun j => G.Adj (r i) (r j))
      have mem {k : ℕ} (hk : G.Adj (r i) (r k)) : k ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_not_ge fun h => hm k h hk),hk⟩
      have hA : A.Nonempty := ⟨i+1,mem (ray i)⟩
      exact ⟨A.max' hA,Finset.le_max' _ _ (mem (ray i)),fun _ =>
        ⟨(Finset.mem_filter.mp (A.max'_mem hA)).2,fun k h hk =>
          h.not_ge (Finset.le_max' _ _ (mem hk))⟩⟩
    · exact ⟨i+1,Nat.lt_succ_self _,fun h => (hi h).elim⟩
  choose next hnext using last
  let f : ℕ → ℕ := Nat.rec N (fun _ i => next i)
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun i => (hnext (f i)).1
  have hn (i : ℕ) : N ≤ f i := mono.monotone (Nat.zero_le i)
  let s : ℕ ↪ V := ⟨fun i => r (f i), r.injective.comp mono.injective⟩
  obtain ⟨a,b,hab,h⟩ := chord s (fun i => ((hnext (f i)).2 (hn i)).1)
  exact ((hnext (f a)).2 (hn a)).2 (f b) (mono hab) h

/-- Each new interval meets the neighbourhood of every earlier left endpoint. -/
theorem cuts (E : ℕ → ℕ → Prop)
    (many : ∀ N : ℕ, ∃ i ≥ N, ∀ M : ℕ, ∃ j ≥ M, E i j) :
    ∃ b : ℕ → ℕ, StrictMono b ∧
      ∀ i j, i < j → ∃ k ∈ Set.Ico (b j) (b (j+1)), E (b i) k := by
  classical
  let H := fun i => ∀ M : ℕ, ∃ j ≥ M, E i j
  have step (m : ℕ) : ∃ n > m, H n ∧
      ∀ i ≤ m, H i → ∃ k ∈ Set.Ico m n, E i k := by
    have pick (i : ℕ) : ∃ k : ℕ, m ≤ k ∧ (H i → E i k) := by
      by_cases h : H i
      · obtain ⟨k,hm,he⟩ := h m
        exact ⟨k,hm,fun _ => he⟩
      · exact ⟨m,le_rfl,fun hi => (h hi).elim⟩
    choose w hw using pick
    let T := (Finset.range (m+1)).sup w
    obtain ⟨n,hn,hh⟩ := many (max m T + 1)
    refine ⟨n,by omega,hh,?_⟩
    intro i hi h
    have hle : w i ≤ T := Finset.le_sup (f:=w) (Finset.mem_range.mpr (by omega : i < m+1))
    exact ⟨w i,⟨(hw i).1,by omega⟩,(hw i).2 h⟩
  choose next hn using step
  obtain ⟨u,_,hu⟩ := many 0
  let b : ℕ → ℕ := Nat.rec u (fun _ m => next m)
  have mono : StrictMono b := strictMono_nat_of_lt_succ fun i => (hn (b i)).1
  have good (i : ℕ) : H (b i) := by
    cases i with
    | zero => exact hu
    | succ i => exact (hn (b i)).2.1
  exact ⟨b,mono,fun i j hij => (hn (b j)).2.2 (b i) (mono hij).le (good i)⟩

theorem clique {V : Type*} (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (chord : ∀ s : ℕ ↪ V, (∀ i, G.Adj (s i) (s (i+1))) →
      ∃ a b : ℕ, a+1 < b ∧ G.Adj (s a) (s b)) :
    ∃ C : ℕ → Set V, (∀ i, (G.induce (C i)).Connected ∧ (C i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (C i) (C j)) ∧
      ∀ i j, i ≠ j → ∃ x ∈ C i, ∃ y ∈ C j, G.Adj x y := by
  obtain ⟨b,mono,touch⟩ := cuts (fun i j => G.Adj (r i) (r j)) (unbounded G r ray chord)
  let C := fun i : ℕ => r '' Set.Ico (b i) (b (i+1))
  have first (i : ℕ) : r (b i) ∈ C i :=
    ⟨b i,⟨le_rfl,mono (Nat.lt_succ_self _)⟩,rfl⟩
  have forward (i j : ℕ) (hij : i < j) : ∃ y ∈ C j, G.Adj (r (b i)) y := by
    obtain ⟨k,hk,he⟩ := touch i j hij
    exact ⟨r k,⟨k,hk,rfl⟩,he⟩
  refine ⟨C,fun i => ⟨?_,r (b i),first i⟩,?_,?_⟩
  · exact OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R1.connected_interval
      G r ray _ _ (mono (Nat.lt_succ_self i))
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨k,⟨hk₁,hk₂⟩,rfl⟩ ⟨l,⟨hl₁,hl₂⟩,he⟩
    have eq := r.injective he
    rcases lt_or_gt_of_ne hij with h|h
    · have := mono.monotone (show i+1 ≤ j from h)
      omega
    · have := mono.monotone (show j+1 ≤ i from h)
      omega
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact ⟨_,first i,forward i j h⟩
    · obtain ⟨y,hy,he⟩ := forward j i h
      exact ⟨y,hy,_,first j,he.symm⟩

/-- This direction requires only countability and a chord on every ray. -/
theorem proper {V : Type*} [Countable V] (G : SimpleGraph V) (r : ℕ ↪ V)
    (ray : ∀ i, G.Adj (r i) (r (i+1)))
    (chord : ∀ s : ℕ ↪ V, (∀ i, G.Adj (s i) (s (i+1))) →
      ∃ a b : ℕ, a+1 < b ∧ G.Adj (s a) (s b)) :
    ∃ B : V → Set V, IsSelfMinorModel G B ∧ ∃ w, ∀ v, w ∉ B v := by
  obtain ⟨C,hC,disj,edges⟩ := clique G r ray chord
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat V
  obtain ⟨w,hw⟩ := (hC 0).2
  have inj : Function.Injective (fun v => g v + 1) := fun _ _ h => hg (Nat.succ.inj h)
  refine ⟨fun v => C (g v + 1),⟨fun v => (hC _).1,fun _ _ h => disj (inj.ne h),
    fun _ _ h => edges _ _ (inj.ne h.ne)⟩,w,?_⟩
  intro v hv
  exact Set.disjoint_left.mp (disj (Nat.zero_ne_add_one (g v))) hw hv

end RayHubs

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R1.H2 := by
  intro V _ _ G _ _ hr chords
  obtain ⟨r,ray⟩ := hr
  have chord (s : ℕ ↪ V) (hs : ∀ i, G.Adj (s i) (s (i+1))) :
      ∃ a b : ℕ, a+1 < b ∧ G.Adj (s a) (s b) := by
    obtain ⟨a,b,lt,_,adj⟩ := chords s hs
    exact ⟨a 0,b 0,lt 0,adj 0⟩
  obtain ⟨B,hB,miss⟩ := RayHubs.proper G r ray chord
  exact ⟨B,hB,Or.inl miss⟩
