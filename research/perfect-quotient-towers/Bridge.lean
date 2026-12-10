import Coherent
import ImagePerfect
import Words

/-! Word witnesses and common perfect subgroups for prescribed quotient maps. -/

namespace PerfectTower

theorem words_iff_compatible_subgroup (T : ℕ → FiniteGrp.{0})
    (q : ∀ k, T (k+1) →* T k) (hq : ∀ k, Function.Surjective (q k)) :
    (∃ (n : ℕ) (w : Fin n → commutator (FreeGroup (Fin n))), ∀ k, ∃ m ≥ k,
      ∃ f : FreeGroup (Fin n) →* T m, Function.Surjective f ∧
        ∀ i, f (FreeGroup.of i) = f (w i).val) ↔
    ∃ S : Subgroup ((k : ℕ) → T k), Group.FG S ∧ commutator S = ⊤ ∧
      (∀ x : S, ∀ k, q k (x.val (k+1)) = x.val k) ∧
      ∀ k, Function.Surjective (fun x : S => x.val k) := by
  constructor
  · rintro ⟨n,w,hw⟩
    obtain ⟨f,hs,he,hcomp⟩ := coherent_words w T q hq hw
    let F : FreeGroup (Fin n) →* ((k : ℕ) → T k) := MonoidHom.pi f
    have hF (i) : F (FreeGroup.of i) = F (w i).val := funext (fun k => he k i)
    obtain ⟨fg,perf⟩ := OMA.R_arxiv_2309_16252_R3.image_fg_perfect F w hF
    refine ⟨F.range,fg,perf,?_,?_⟩
    · rintro ⟨x,y,rfl⟩ k
      exact DFunLike.congr_fun (hcomp k) y
    · intro k y
      obtain ⟨x,hx⟩ := hs k y
      exact ⟨⟨F x,x,rfl⟩,hx⟩
  · rintro ⟨S,fg,perf,_,onto⟩
    obtain ⟨s,hs⟩ := fg.out
    obtain ⟨f,w,hf,hw⟩ :=
      OMA.R_arxiv_2309_16252_R1_H1_R2.single_stage_words (d := s.card)
        perf ⟨s,le_rfl,hs⟩
    refine ⟨s.card,w,fun k => ?_⟩
    let ev : S →* T k := (Pi.evalMonoidHom (fun j => (T j : Type)) k).comp S.subtype
    exact ⟨k,le_rfl,ev.comp f,(onto k).comp hf,fun i => congrArg ev (hw i)⟩

end PerfectTower

#print axioms PerfectTower.words_iff_compatible_subgroup

