import OMAReductions.R_arxiv_2309_16252_R1_H1_R2
import Words

/-! A quotient-tower criterion using strictly increasing orders. -/

namespace OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1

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

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R1_H1_R2.H2 := by
  intro boundedCover strictCover d hd T eligible step
  by_cases hb : ∃ B : ℕ, ∀ k, Nat.card (T k) ≤ B
  · obtain ⟨K,hK⟩ := boundedCover T step hb
    obtain ⟨f,w,hf,hw⟩ := OMA.R_arxiv_2309_16252_R1_H1_R2.single_stage_words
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
    obtain ⟨f,w,hf,hw⟩ := OMA.R_arxiv_2309_16252_R1_H1_R2.single_stage_words
      (d := t.card) perf ⟨t,le_rfl,ht⟩
    refine ⟨t.card,w,fun k => ?_⟩
    let ev : S →* T (s k) :=
      (Pi.evalMonoidHom (fun j => (T (s j) : Type)) k).comp S.subtype
    exact ⟨s k,hinc.id_le k,ev.comp f,(onto k).comp hf,fun i => congrArg ev (hw i)⟩

end OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1

#print axioms OMA.R_arxiv_2309_16252_R1_H1_R2_H2_R1.main

