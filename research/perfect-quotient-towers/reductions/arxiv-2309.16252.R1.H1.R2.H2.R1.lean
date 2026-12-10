import OMAReductions.R_arxiv_2309_16252_R1_H1_R2

-- Credit: @William7743
/-! A bounded-order tower has one finite stage covering all its terms. In an unbounded
tower, a cofinal subsequence has strictly increasing orders. For the latter, one
finitely generated perfect subgroup of compatible sequences gives a uniform system
of ordinary commutator words at arbitrarily late stages. -/

namespace OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1

/-- At any single stage, a generating tuple for a perfect group lifts to a
tuple of words in the commutator subgroup of its free group. -/
private theorem single_stage_words {H : Type*} [Group H] {d : ℕ}
    (perfect : commutator H = ⊤)
    (gen : ∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) :
    ∃ (f : FreeGroup (Fin d) →* H) (w : Fin d → commutator (FreeGroup (Fin d))),
      Function.Surjective f ∧ ∀ i, f (FreeGroup.of i) = f (w i).val := by
  classical
  obtain ⟨s, hcard, hgen⟩ := gen
  let e := s.equivFin
  let tuple (i : Fin d) : H :=
    if hi : i.val < s.card then (e.symm ⟨i.val, hi⟩).val else 1
  have subset_range : (s : Set H) ⊆ Set.range tuple := by
    intro x hx
    let a : s := ⟨x, hx⟩
    refine ⟨Fin.castLE hcard (e a), ?_⟩
    change (if hi : (e a).val < s.card then (e.symm ⟨(e a).val, hi⟩).val else 1) = x
    simp [a]
  let f := FreeGroup.lift tuple
  have surj : Function.Surjective f := by
    apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
    apply eq_top_iff.mpr
    rw [← hgen]
    exact Subgroup.closure_mono subset_range
  have map_top : (commutator (FreeGroup (Fin d))).map f = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr surj, ← commutator_def, perfect]
  have lift_word (i : Fin d) :
      ∃ w : commutator (FreeGroup (Fin d)), f (FreeGroup.of i) = f w.val := by
    have h : f (FreeGroup.of i) ∈ (commutator (FreeGroup (Fin d))).map f := by
      rw [map_top]
      exact Subgroup.mem_top _
    obtain ⟨w, hcomm, hw⟩ := Subgroup.mem_map.mp h
    exact ⟨⟨w, hcomm⟩, hw.symm⟩
  choose words hwords using lift_word
  exact ⟨f, words, surj, hwords⟩

theorem strict_subsequence {a : ℕ → ℕ} (ha : Monotone a) (unbounded : ¬ ∃ B, ∀ k, a k ≤ B) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ StrictMono (fun j => a (s j)) := by
  have step (i : ℕ) : ∃ j, i < j ∧ a i < a j := by
    obtain ⟨j,hj⟩ : ∃ j, a i < a j := by
      by_contra! h
      exact unbounded ⟨a i,h⟩
    exact ⟨j,lt_of_not_ge (fun h => hj.not_ge (ha h)),hj⟩
  choose next hn hv using step
  let s : ℕ → ℕ := Nat.rec 0 (fun _ i => next i)
  exact ⟨s,strictMono_nat_of_lt_succ (fun k => hn (s k)),
    strictMono_nat_of_lt_succ (fun k => hv (s k))⟩

/-- Every tower of bounded orders admits one finite stage covering all of its stages. -/
def H1 : Prop := ∀ T : ℕ → FiniteGrp.{0},
  (∀ k, ∃ q : T (k+1) →* T k, Function.Surjective q) →
  (∃ B : ℕ, ∀ k, Nat.card (T k) ≤ B) →
  ∃ K : ℕ, ∀ k, ∃ f : T K →* T k, Function.Surjective f

/-- The compatible sequences in a strictly growing tower have a finitely generated
perfect subgroup projecting onto each stage. -/
def H2 : Prop := ∀ d : ℕ, 2 ≤ d → ∀ T : ℕ → FiniteGrp.{0},
  (∀ k, commutator (T k) = ⊤ ∧ ∃ s : Finset (T k), s.card ≤ d ∧
    Subgroup.closure (s : Set (T k)) = ⊤) →
  StrictMono (fun k => Nat.card (T k)) →
  ∀ q : (k : ℕ) → T (k+1) →* T k, (∀ k, Function.Surjective (q k)) →
  ∃ S : Subgroup ((k : ℕ) → T k), Group.FG S ∧ commutator S = ⊤ ∧
    (∀ x : S, ∀ k, q k (x.val (k+1)) = x.val k) ∧
    ∀ k, Function.Surjective (fun x : S => x.val k)

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R1_H1_R2.H2 := by
  intro boundedCover strictCover d hd T eligible step
  by_cases hb : ∃ B : ℕ, ∀ k, Nat.card (T k) ≤ B
  · obtain ⟨K,hK⟩ := boundedCover T step hb
    obtain ⟨f,w,hf,hw⟩ := single_stage_words
      (eligible K).1 (eligible K).2
    refine ⟨d,w,fun k => ?_⟩
    obtain ⟨q,hq⟩ := hK k
    exact ⟨k,le_rfl,q.comp f,hq.comp hf,fun i => congrArg q (hw i)⟩
  · have mono : Monotone (fun k => Nat.card (T k)) := by
      intro i j hij
      obtain ⟨q,hq⟩ := OMA.R_arxiv_2309_16252_R1_H1_R2.towerCover step hij
      exact Nat.card_le_card_of_surjective q hq
    obtain ⟨s,hinc,hord⟩ := strict_subsequence mono hb
    choose q hq using fun k => OMA.R_arxiv_2309_16252_R1_H1_R2.towerCover step
      (hinc (Nat.lt_succ_self k)).le
    obtain ⟨S,fg,perf,_,onto⟩ := strictCover d hd (fun k => T (s k))
      (fun k => eligible (s k)) hord q hq
    obtain ⟨t,ht⟩ := fg.out
    obtain ⟨f,w,hf,hw⟩ := single_stage_words
      (d := t.card) perf ⟨t,le_rfl,ht⟩
    refine ⟨t.card,w,fun k => ?_⟩
    let ev : S →* T (s k) :=
      (Pi.evalMonoidHom (fun j => (T (s j) : Type)) k).comp S.subtype
    exact ⟨s k,hinc.id_le k,ev.comp f,(onto k).comp hf,fun i => congrArg ev (hw i)⟩

end OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1
