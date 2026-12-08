import OMAReductions.R_arxiv_2309_16252_R3
import Mathlib

/-!
# Finite tests for Nikolov's conjectures on perfect groups

This file proves the finite common-cover theorem (Pagano and Shusterman,
Proposition 7.6), including the generating-tuple lifting lemma of Gaschütz.
It constructs the universal profinite group of B1 from the explicit *finite*
uniform commutator bound of Nikolov and Segal. The width bound is an input.
It also proves A implies B2 and characterizes B2 by a uniform finite menu of
commutator words in the finite quotients of each fixed profinite group.
Conjecture A and Conjecture B2 remain open.

Nikolov: https://arxiv.org/abs/2309.16252 .
Pagano and Shusterman, section 7: https://arxiv.org/abs/2609.30200 .
Nikolov and Segal, finite uniform bound: https://arxiv.org/abs/math/0604399 .
-/
section

def PerfectWithGeneratorBound (d : ℕ) (H : Type) [Group H] : Prop :=
  commutator H = ⊤ ∧
    ∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤

private theorem perfectWithGeneratorBound_map {d : ℕ} {H K : Type} [Group H] [Group K]
    (e : H ≃* K) (h : PerfectWithGeneratorBound d H) : PerfectWithGeneratorBound d K := by
  let f := e.toMonoidHom
  have htop : Subgroup.map f ⊤ = ⊤ := Subgroup.map_top_of_surjective f e.surjective
  obtain ⟨hp, s, hs, hc⟩ := h
  refine ⟨?_, s.map e.toEquiv.toEmbedding, by simpa using hs, ?_⟩
  · rw [commutator_def, ← htop, ← Subgroup.map_commutator]
    rw [← commutator_def, hp]
  · rw [Finset.coe_map]
    change Subgroup.closure (f '' (s : Set H)) = ⊤
    rw [← f.map_closure, hc, htop]

private abbrev PerfectMultiplicationCode (d : ℕ) :=
  {c : (Σ k : ℕ, Fin k → Fin k → Fin k) //
    ∃ g : Group (Fin c.1),
      g.toMul.mul = c.2 ∧ @PerfectWithGeneratorBound d (Fin c.1) g}

theorem finite_perfect_representatives (d : ℕ) :
    ∃ (G : ℕ → Type) (grp : ∀ n, Group (G n)) (_ : ∀ n, Finite (G n)),
      (∀ n, @PerfectWithGeneratorBound d (G n) (grp n)) ∧
      ∀ (H : Type) [Group H] [Finite H], PerfectWithGeneratorBound d H →
        ∃ n, Nonempty (@MulEquiv (G n) H (grp n).toMul inferInstance) := by
  classical
  have hunit : PerfectWithGeneratorBound d PUnit :=
    ⟨Subsingleton.elim _ _, ∅, by simp, Subsingleton.elim _ _⟩
  let eunit := Equiv.ofUnique (Fin 1) PUnit
  let gunit := eunit.group
  have : Nonempty (PerfectMultiplicationCode d) :=
    ⟨⟨⟨1, gunit.toMul.mul⟩, gunit, rfl, @perfectWithGeneratorBound_map d PUnit (Fin 1) inferInstance gunit (@MulEquiv.symm (Fin 1) PUnit gunit.toMul inferInstance eunit.mulEquiv) hunit⟩⟩
  obtain ⟨codes, hcodes⟩ := exists_surjective_nat (PerfectMultiplicationCode d)
  let G (n : ℕ) := Fin (codes n).val.1
  let grp (n : ℕ) : Group (G n) := (codes n).property.choose
  refine ⟨G, grp, fun n => inferInstanceAs (Finite (Fin (codes n).val.1)),
    fun n => (codes n).property.choose_spec.2, ?_⟩
  intro H _ _ h
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin H
  let gk := e.symm.group
  let ek : @MulEquiv (Fin k) H gk.toMul inferInstance := e.symm.mulEquiv
  let c : PerfectMultiplicationCode d :=
    ⟨⟨k, gk.toMul.mul⟩, gk, rfl, @perfectWithGeneratorBound_map d H (Fin k) inferInstance gk (@MulEquiv.symm (Fin k) H gk.toMul inferInstance ek) h⟩
  obtain ⟨n, hn⟩ := hcodes c
  let makeEquiv (c' : PerfectMultiplicationCode d) (hc : c' = c) :
      @MulEquiv (Fin c'.val.1) H c'.property.choose.toMul inferInstance := by
    subst c'
    refine @MulEquiv.trans (Fin k) (Fin k) H c.property.choose.toMul gk.toMul inferInstance
      (@MulEquiv.mk (Fin k) (Fin k) c.property.choose.toMul gk.toMul (Equiv.refl _) ?_) ek
    intro a b
    exact congrFun (congrFun c.property.choose_spec.1 a) b
  exact ⟨n, ⟨makeEquiv (codes n) hn⟩⟩


end

section

namespace FiniteTowerTuples

private def retreat {V : ℕ → Type*} (g : ∀ n, V (n + 1) → V n)
    {i j : ℕ} (h : i ≤ j) : V j → V i :=
  Nat.leRecOn (C := fun j => V j → V i) h (fun {k} p x => p (g k x)) id

theorem exists_compatible {V : ℕ → Type*} [∀ n, Finite (V n)] [∀ n, Nonempty (V n)]
    (g : ∀ n, V (n + 1) → V n) :
    ∃ x : ∀ n, V n, ∀ n, g n (x (n + 1)) = x n := by
  have htrans : ∀ ⦃i j k : ℕ⦄ (hij : i ≤ j) (hjk : j ≤ k) (x : V k),
      retreat g hij (retreat g hjk x) = retreat g (hij.trans hjk) x := by
    intro i j k hij hjk
    induction k, hjk using Nat.le_induction with
    | base => simp [retreat, Nat.leRecOn_self]
    | succ k hjk ih =>
      intro x
      simpa only [retreat, Nat.leRecOn_succ hjk, Nat.leRecOn_succ (hij.trans hjk)] using ih (g k x)
  obtain ⟨x, hx⟩ := exists_seq_forall_proj_of_forall_finite (retreat g)
    (fun a => by simp [retreat, Nat.leRecOn_self]) htrans
    (fun _ _ => Set.toFinite _)
  refine ⟨x, fun n => ?_⟩
  simpa [retreat, Nat.leRecOn_succ', Nat.leRecOn_self] using hx (Nat.le_succ n)

theorem exists_generating_compatible {G : ℕ → Type*} [∀ n, Group (G n)] [∀ n, Finite (G n)]
    {d : ℕ} (g : ∀ n, G (n + 1) →* G n) (hg : ∀ n, Function.Surjective (g n))
    (hgen : ∀ n, ∃ x : Fin d → G n, Subgroup.closure (Set.range x) = ⊤) :
    ∃ x : ∀ n, Fin d → G n, (∀ n, Subgroup.closure (Set.range (x n)) = ⊤) ∧
      ∀ n i, g n (x (n + 1) i) = x n i := by
  let V : ℕ → Type _ := fun n => {x : Fin d → G n // Subgroup.closure (Set.range x) = ⊤}
  let (n : ℕ) : Finite (V n) := inferInstanceAs (Finite {x : Fin d → G n // _})
  let (n : ℕ) : Nonempty (V n) := let ⟨x, hx⟩ := hgen n; ⟨⟨x, hx⟩⟩
  let f (n : ℕ) (x : V (n + 1)) : V n :=
    ⟨(g n) ∘ x.val, by
      rw [Set.range_comp, ← MonoidHom.map_closure, x.property, Subgroup.map_top_of_surjective _ (hg n)]⟩
  obtain ⟨x, hx⟩ := exists_compatible f
  exact ⟨fun n => (x n).val, fun n => (x n).property,
    fun n i => congrArg (fun y : V n => y.val i) (hx n)⟩

end FiniteTowerTuples



end

section

open Set Filter
open scoped Topology

namespace PerfTower

universe u

variable (G : ℕ → Type u) [∀ n, Group (G n)]
variable (f : ∀ n, G (n + 1) →* G n)

/-- The subgroup of compatible sequences in a tower of groups. -/
def threads : Subgroup ((n : ℕ) → G n) where
  carrier := {x | ∀ n, f n (x (n + 1)) = x n}
  one_mem' n := (f n).map_one
  mul_mem' {x y} hx hy n := by
    change f n (x (n + 1) * y (n + 1)) = x n * y n
    rw [map_mul, hx n, hy n]
  inv_mem' {x} hx n := by
    change f n (x (n + 1))⁻¹ = (x n)⁻¹
    rw [map_inv, hx n]

lemma compatible (x : threads G f) (n : ℕ) :
    f n (x.1 (n + 1)) = x.1 n := x.2 n

/-- Evaluation at a stage of the tower. -/
def eval (n : ℕ) : threads G f →* G n where
  toFun x := x.1 n
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma eval_apply (n : ℕ) (x : threads G f) :
    eval G f n x = x.1 n := rfl

lemma eval_surjective (hf : ∀ n, Function.Surjective (f n)) (n : ℕ) :
    Function.Surjective (eval G f n) := by
  induction n generalizing G with
  | zero =>
      intro a
      let x : (j : ℕ) → G j :=
        Nat.rec a (fun j b => Classical.choose (hf j b))
      have hx : ∀ j, f j (x (j + 1)) = x j := fun j =>
        Classical.choose_spec (hf j (x j))
      exact ⟨⟨x, hx⟩, rfl⟩
  | succ n ih =>
      intro a
      let H : ℕ → Type u := fun j => G (j + 1)
      let g : ∀ j, H (j + 1) →* H j := fun j => f (j + 1)
      obtain ⟨y, hy⟩ := ih H g (fun j => hf (j + 1)) a
      let x : (j : ℕ) → G j
        | 0 => f 0 (y.1 0)
        | j + 1 => y.1 j
      have hx : ∀ j, f j (x (j + 1)) = x j := by
        intro j
        cases j with
        | zero => rfl
        | succ j => exact compatible H g y j
      exact ⟨⟨x, hx⟩, hy⟩

section Topology

variable [∀ n, TopologicalSpace (G n)]

lemma continuous_eval (n : ℕ) : Continuous (eval G f n) :=
  (continuous_apply n).comp continuous_subtype_val

section Discrete

variable [∀ n, DiscreteTopology (G n)]

lemma isClosed_threads : IsClosed (↑(threads G f) : Set ((n : ℕ) → G n)) := by
  change IsClosed {x : (n : ℕ) → G n | ∀ n, f n (x (n + 1)) = x n}
  rw [show {x : (n : ℕ) → G n | ∀ n, f n (x (n + 1)) = x n} =
    ⋂ n, {x : (j : ℕ) → G j | f n (x (n + 1)) = x n} by ext x; simp]
  exact isClosed_iInter fun n => isClosed_eq
    (continuous_of_discreteTopology.comp (continuous_apply (n + 1))) (continuous_apply n)

/-- The inverse limit of a tower of finite discrete groups. -/
abbrev profinite [∀ n, Finite (G n)] : ProfiniteGrp.{u} :=
  letI : ∀ n, CompactSpace (G n) := fun _ => Finite.compactSpace
  letI : CompactSpace (threads G f) := isCompact_iff_compactSpace.mp (isClosed_threads G f).isCompact
  ProfiniteGrp.of (threads G f)

end Discrete

omit [∀ n, TopologicalSpace (G n)] in
lemma coordinate_eq_of_le (x y : threads G f) {i j : ℕ} (hij : i ≤ j)
    (h : x.1 j = y.1 j) : x.1 i = y.1 i := by
  induction hij with
  | refl => exact h
  | step hij ih =>
      apply ih
      rw [← compatible G f x, ← compatible G f y, h]

/-- Surjectivity at each stage implies density in the inverse limit. -/
lemma dense_of_eval_surjective (S : Set (threads G f))
    (h : ∀ n, Function.Surjective (fun x : S => eval G f n x.1)) :
    Dense S := by
  intro x
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_subtype, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi'] at hV
  obtain ⟨I, W, hW, hWV⟩ := hV
  obtain ⟨y, hy⟩ := h (I.sup id) (x.1 (I.sup id))
  have hyi : ∀ i ∈ I, y.1.1 i = x.1 i := fun i hi =>
    coordinate_eq_of_le G f y.1 x (Finset.le_sup (f := id) hi) hy
  have hyV : y.1.1 ∈ V := hWV (fun i hi => (hyi i hi).symm ▸ mem_of_mem_nhds (hW i))
  exact ⟨y.1, hVU hyV, y.2⟩

end Topology
end PerfTower

end

section

/-! Uniform commutator witnesses and generators pass to the inverse limit of finite groups. -/
namespace PerfectTowerConstruction
open scoped commutatorElement

private def word {K : Type*} [Group K] {w : ℕ} (t : Fin w → K × K) : K :=
  (List.ofFn fun i => ⁅(t i).1, (t i).2⁆).prod

private theorem word_map {A B : Type*} [Group A] [Group B] (f : A →* B)
    {w : ℕ} (t : Fin w → A × A) :
    f (word t) = word (fun i => (f (t i).1, f (t i).2)) := by
  simp [word, MonoidHom.map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement]

theorem perfect_of_width (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Finite (G n)]
    (f : ∀ n, G (n+1) →* G n) {w : ℕ}
    (hw : ∀ n (x : G n), ∃ t : Fin w → G n × G n,
      (List.ofFn fun i => ⁅(t i).1,(t i).2⁆).prod = x) :
    commutator (PerfTower.threads G f) = ⊤ := by
  apply top_unique
  intro x _
  let V (n : ℕ) := {t : Fin w → G n × G n // word t = x.val n}
  let (n : ℕ) : Finite (V n) := inferInstanceAs (Finite {t : Fin w → G n × G n // _})
  let (n : ℕ) : Nonempty (V n) := let ⟨t,ht⟩ := hw n (x.val n); ⟨⟨t,ht⟩⟩
  let step (n : ℕ) (t : V (n+1)) : V n :=
    ⟨fun i => (f n (t.val i).1,f n (t.val i).2), by
      rw [← word_map, t.property, PerfTower.compatible]⟩
  obtain ⟨t, ht⟩ := FiniteTowerTuples.exists_compatible step
  let A (i : Fin w) : PerfTower.threads G f :=
    ⟨fun n => ((t n).val i).1, fun n => congrArg (fun q : V n => (q.val i).1) (ht n)⟩
  let B (i : Fin w) : PerfTower.threads G f :=
    ⟨fun n => ((t n).val i).2, fun n => congrArg (fun q : V n => (q.val i).2) (ht n)⟩
  have hx : word (fun i => (A i,B i)) = x := by
    apply Subtype.ext
    funext n
    exact (word_map (PerfTower.eval G f n) _).trans (t n).property
  rw [← hx]
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem padded_tuple {G : Type} [Group G] {d : ℕ} (s : Finset G) (hs : s.card ≤ d)
    (hc : Subgroup.closure (s : Set G) = ⊤) :
    ∃ t : Fin d → G, Subgroup.closure (Set.range t) = ⊤ := by
  classical
  let e : s ↪ Fin d := (Fintype.equivFin s).toEmbedding.trans
    (Fin.castLEEmb (by simpa only [Fintype.card_coe] using hs))
  let t : Fin d → G := Function.extend e Subtype.val (fun _ => 1)
  refine ⟨t, top_unique (hc ▸ ?_)⟩
  apply Subgroup.closure_mono
  intro y hy
  exact ⟨e ⟨y,hy⟩, e.injective.extend_apply _ _ _⟩

theorem top_generated (G : ℕ → Type) [∀ n, Group (G n)] [∀ n, Finite (G n)]
    [∀ n, TopologicalSpace (G n)] (f : ∀ n, G (n+1) →* G n)
    (hf : ∀ n, Function.Surjective (f n)) {d : ℕ}
    (hgen : ∀ n, ∃ t : Fin d → G n, Subgroup.closure (Set.range t) = ⊤) :
    ∃ s : Finset (PerfTower.threads G f), Dense (Subgroup.closure (s : Set (PerfTower.threads G f)) : Set (PerfTower.threads G f)) := by
  classical
  obtain ⟨t, hg, hc⟩ := FiniteTowerTuples.exists_generating_compatible f hf hgen
  let x (i : Fin d) : PerfTower.threads G f := ⟨fun n => t n i, fun n => hc n i⟩
  refine ⟨Finset.univ.image x, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply PerfTower.dense_of_eval_surjective
  intro n y
  have hh : (Subgroup.closure (Set.range x)).map (PerfTower.eval G f n) = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]; exact hg n
  obtain ⟨z,hz,hy⟩ := (show y ∈ (Subgroup.closure (Set.range x)).map (PerfTower.eval G f n) by rw [hh]; trivial)
  exact ⟨⟨z,hz⟩,hy⟩

end PerfectTowerConstruction

end

section

/-! Finite common covers and uniform commutator width furnish the universal perfect profinite group. -/
namespace FiniteProfiniteInputs

open scoped commutatorElement

/-- Proposition 7.6 of Pagano and Shusterman. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B],
    PerfectWithGeneratorBound d A → PerfectWithGeneratorBound d B →
    ∃ (C : Type) (_ : Group C) (_ : Finite C), PerfectWithGeneratorBound d C ∧
      (∃ f : C →* A, Function.Surjective f) ∧ (∃ g : C →* B, Function.Surjective g)

/-- The finite perfect case of the uniform commutator theorem of Nikolov and Segal. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ w : ℕ, ∀ (G : Type) [Group G] [Finite G],
    PerfectWithGeneratorBound d G → ∀ x : G,
    ∃ t : Fin w → G × G, (List.ofFn fun i => ⁅(t i).1,(t i).2⁆).prod = x

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3.H1 := by
  classical
  intro cover width d hd
  obtain ⟨w, hw⟩ := width d hd
  obtain ⟨H,gH,fH,hH,allH⟩ := finite_perfect_representatives d
  let Obj := (K : Type) ×' (inst : Group K) ×' Finite K ×' @PerfectWithGeneratorBound d K inst
  let carrier (o : Obj) : Type := o.1
  let (o : Obj) : Group (carrier o) := o.2.1
  let (o : Obj) : Finite (carrier o) := o.2.2.1
  have step (n : ℕ) (o : Obj) : ∃ p : Obj,
      (∃ f : carrier p →* carrier o, Function.Surjective f) ∧
        (∃ g : carrier p →* H (n+1), Function.Surjective g) := by
    obtain ⟨C,inst,fin,good,h₁,h₂⟩ := cover d hd (carrier o) (H (n+1)) o.2.2.2 (hH _)
    exact ⟨⟨C,inst,fin,good⟩,h₁,h₂⟩
  let stages : ℕ → Obj := Nat.rec (⟨H 0,gH 0,fH 0,hH 0⟩ : Obj)
    (fun n o => (step n o).choose)
  let G (n : ℕ) := carrier (stages n)
  let (n : ℕ) : Group (G n) := (stages n).2.1
  let (n : ℕ) : Finite (G n) := (stages n).2.2.1
  have good (n : ℕ) : PerfectWithGeneratorBound d (G n) := (stages n).2.2.2
  let f (n : ℕ) : G (n+1) →* G n := (step n (stages n)).choose_spec.1.choose
  have hf (n : ℕ) : Function.Surjective (f n) := (step n (stages n)).choose_spec.1.choose_spec
  have hh (n : ℕ) : ∃ g : G n →* H n, Function.Surjective g := by
    cases n with
    | zero => exact ⟨MonoidHom.id _,Function.surjective_id⟩
    | succ n => exact (step n (stages n)).choose_spec.2
  let (n : ℕ) : TopologicalSpace (G n) := ⊥
  let (n : ℕ) : DiscreteTopology (G n) := ⟨rfl⟩
  let P := PerfTower.profinite G f
  have generators (n : ℕ) : ∃ t : Fin d → G n, Subgroup.closure (Set.range t) = ⊤ := by
    obtain ⟨s,hs,hc⟩ := (good n).2
    exact PerfectTowerConstruction.padded_tuple s hs hc
  refine ⟨P, PerfectTowerConstruction.top_generated G f hf generators,
    PerfectTowerConstruction.perfect_of_width G f (fun n => hw (G n) (good n)),?_⟩
  intro K _ _ hperf hgen
  obtain ⟨n,⟨e⟩⟩ := allH K ⟨hperf,hgen⟩
  obtain ⟨g,hg⟩ := hh n
  let phi := e.toMonoidHom.comp (g.comp (PerfTower.eval G f n))
  let : TopologicalSpace K := ⊥
  let : DiscreteTopology K := ⟨rfl⟩
  refine ⟨phi, ?_, e.surjective.comp (hg.comp (PerfTower.eval_surjective G f hf n))⟩
  exact (continuous_of_discreteTopology (f := e.toMonoidHom.comp g)).comp (PerfTower.continuous_eval G f n)

end FiniteProfiniteInputs

end

section

open scoped BigOperators

namespace GeneratingTupleLift

variable {A Q : Type*} [Group A] [Group Q] {d : ℕ}

abbrev generated (a : Fin d → A) : Subgroup A := Subgroup.closure (Set.range a)

private theorem map_generated (f : A →* Q) (a : Fin d → A) :
    (generated a).map f = generated (f ∘ a) := by
  rw [generated, f.map_closure, ← Set.range_comp]

/-- Gaschütz's lifting lemma for generating tuples of finite groups. -/
theorem lifting [Finite A] (f : A →* Q) (hf : Function.Surjective f)
    (a₀ : Fin d → A) (ha₀ : generated a₀ = ⊤)
    (q : Fin d → Q) (hq : generated q = ⊤) :
    ∃ a : Fin d → A, generated a = ⊤ ∧ f ∘ a = q := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite (Subgroup A)
  let q₀ := f ∘ a₀
  have hq₀ : generated q₀ = ⊤ := by
    rw [← map_generated, ha₀, Subgroup.map_top_of_surjective f hf]
  let lifts (r : Fin d → Q) (S : Subgroup A) : Finset (Fin d → A) :=
    Finset.univ.filter fun a => f ∘ a = r ∧ generated a ≤ S
  let exactLifts (r : Fin d → Q) (S : Subgroup A) : Finset (Fin d → A) :=
    Finset.univ.filter fun a => f ∘ a = r ∧ generated a = S
  have lift_if_map_top (S : Subgroup A) (r : Fin d → Q) (h : S.map f = ⊤) :
      (lifts r S).Nonempty := by
    have hpre (i : Fin d) : ∃ x, x ∈ S ∧ f x = r i := by
      have hm : r i ∈ S.map f := by rw [h]; exact Subgroup.mem_top _
      exact Subgroup.mem_map.mp hm
    choose b hb hb' using hpre
    refine ⟨b, ?_⟩
    simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨funext hb', (Subgroup.closure_le S).2 (Set.range_subset_iff.mpr hb)⟩
  have map_top_if_lift (S : Subgroup A) (r : Fin d → Q) (hr : generated r = ⊤)
      {a} (ha : a ∈ lifts r S) : S.map f = ⊤ := by
    simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hm := Subgroup.map_mono (f := f) ha.2
    rwa [map_generated, ha.1, hr, top_le_iff] at hm
  have total (S : Subgroup A) : (lifts q S).card = (lifts q₀ S).card := by
    by_cases hS : S.map f = ⊤
    · obtain ⟨b, hb⟩ := lift_if_map_top S q hS
      obtain ⟨c, hc⟩ := lift_if_map_top S q₀ hS
      simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and] at hb hc
      let shift (i : Fin d) := c i * (b i)⁻¹
      have hs (i : Fin d) : shift i ∈ S :=
        S.mul_mem (hc.2 (Subgroup.subset_closure ⟨i, rfl⟩))
          (S.inv_mem (hb.2 (Subgroup.subset_closure ⟨i, rfl⟩)))
      have hs' (i : Fin d) : f (shift i) = q₀ i * (q i)⁻¹ := by
        dsimp [shift]
        have hc' : f (c i) = q₀ i := congrFun hc.1 i
        have hb' : f (b i) = q i := congrFun hb.1 i
        rw [map_mul, map_inv, hc', hb']
      apply Finset.card_bij (fun a _ i => shift i * a i)
      · intro a ha
        simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        refine ⟨funext (fun i => ?_), (Subgroup.closure_le S).2 (Set.range_subset_iff.mpr ?_)⟩
        · change f (shift i * a i) = q₀ i
          have ha' : f (a i) = q i := congrFun ha.1 i
          rw [map_mul, hs', ha', inv_mul_cancel_right]
        · exact fun i => S.mul_mem (hs i) (ha.2 (Subgroup.subset_closure ⟨i, rfl⟩))
      · intro a _ b _ he
        exact funext fun i => mul_left_cancel (congrFun he i)
      · intro a ha
        simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨fun i => (shift i)⁻¹ * a i, ?_, funext fun i => mul_inv_cancel_left _ _⟩
        simp only [lifts, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨funext (fun i => ?_), (Subgroup.closure_le S).2 (Set.range_subset_iff.mpr ?_)⟩
        · change f ((shift i)⁻¹ * a i) = q i
          have ha' : f (a i) = q₀ i := congrFun ha.1 i
          rw [map_mul, map_inv, hs', ha', mul_inv_rev, inv_inv, inv_mul_cancel_right]
        · exact fun i => S.mul_mem (S.inv_mem (hs i)) (ha.2 (Subgroup.subset_closure ⟨i, rfl⟩))
    · have hempty (r : Fin d → Q) (hr : generated r = ⊤) : lifts r S = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro a ha
        exact hS (map_top_if_lift S r hr ha)
      rw [hempty q hq, hempty q₀ hq₀]
  let below (S : Subgroup A) : Finset (Subgroup A) := Finset.univ.filter (· ≤ S)
  have zeta (r : Fin d → Q) (S : Subgroup A) :
      (lifts r S).card = ∑ T ∈ below S, (exactLifts r T).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := generated) (t := below S) (by
      intro a ha
      simpa [below] using (Finset.mem_filter.mp ha).2.2)]
    apply Finset.sum_congr rfl
    intro T hT
    congr 1
    ext a
    have hTS : T ≤ S := by simpa [below] using hT
    simp only [lifts, exactLifts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hTS⟩, h.2⟩⟩
  have equal (S : Subgroup A) : (exactLifts q S).card = (exactLifts q₀ S).card := by
    induction S using WellFoundedLT.induction with
    | ind S ih =>
      have hmem : S ∈ below S := by simp [below]
      have hsums : ∑ T ∈ below S, (exactLifts q T).card =
          ∑ T ∈ below S, (exactLifts q₀ T).card :=
        (zeta q S).symm.trans ((total S).trans (zeta q₀ S))
      have hless : ∑ T ∈ (below S).erase S, (exactLifts q T).card =
          ∑ T ∈ (below S).erase S, (exactLifts q₀ T).card := by
        apply Finset.sum_congr rfl
        intro T hT
        have hh := Finset.mem_erase.mp hT
        exact ih T (lt_of_le_of_ne (by simpa [below] using hh.2) hh.1)
      rw [← Finset.sum_erase_add _ _ hmem, ← Finset.sum_erase_add _ _ hmem, hless] at hsums
      exact Nat.add_left_cancel hsums
  have hpos : 0 < (exactLifts q ⊤).card := by
    rw [equal, Finset.card_pos]
    exact ⟨a₀, by simp [exactLifts, q₀, ha₀]⟩
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  simp only [exactLifts, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exact ⟨a, ha.2, ha.1⟩

end GeneratingTupleLift



end

section

namespace ChiefFactorInduction

universe u

def Good (d : ℕ) (H : Type u) [Group H] : Prop :=
  commutator H = ⊤ ∧ ∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤

def HasCommon (d : ℕ) (A B : Type u) [Group A] [Group B] : Prop :=
  ∃ (C : Type u) (groupC : Group C) (_ : Finite C),
    @Good d C groupC ∧
      (∃ f : C →* A, Function.Surjective f) ∧
      (∃ g : C →* B, Function.Surjective g)

def ChiefLift (d : ℕ) : Prop :=
  ∀ (A B Q : Type u) [Group A] [Group B] [Group Q] [Finite A] [Finite B] [Finite Q],
    Good d A → Good d B → Good d Q →
    ∀ (f : A →* Q) (g : B →* Q),
      Function.Surjective f → Function.Surjective g → g.ker ≠ ⊥ →
      (∀ N : Subgroup B, N.Normal → N ≤ g.ker → N = ⊥ ∨ N = g.ker) →
      HasCommon d A B

theorem good_of_surjective {d : ℕ} {A B : Type u} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (good : Good d A) : Good d B := by
  classical
  have htop : (⊤ : Subgroup A).map f = ⊤ :=
    Subgroup.map_top_of_surjective f hf
  obtain ⟨hperfect, s, hs, hgen⟩ := good
  constructor
  · have hmap : (commutator A).map f = commutator B := by
      rw [commutator_def, Subgroup.map_commutator, htop, ← commutator_def]
    rw [← hmap, hperfect, htop]
  · refine ⟨s.image f, (Finset.card_image_le).trans hs, ?_⟩
    rw [Finset.coe_image, ← f.map_closure, hgen, htop]

private theorem exists_chief {B : Type u} [Group B] [Finite B]
    (hB : (⊤ : Subgroup B) ≠ ⊥) :
    ∃ K : Subgroup B, K.Normal ∧ K ≠ ⊥ ∧
      ∀ N : Subgroup B, N.Normal → N ≤ K → N = ⊥ ∨ N = K := by
  classical
  let : Finite (Subgroup B) := Finite.of_injective
    (fun H : Subgroup B => (H : Set B)) SetLike.coe_injective
  let := Fintype.ofFinite (Subgroup B)
  let candidates := Finset.univ.filter fun H : Subgroup B => H.Normal ∧ H ≠ ⊥
  have hmem (H : Subgroup B) : H ∈ candidates ↔ H.Normal ∧ H ≠ ⊥ := by
    simp [candidates]
  have hne : candidates.Nonempty := ⟨⊤, (hmem ⊤).mpr ⟨inferInstance, hB⟩⟩
  obtain ⟨K, hK, hmin⟩ :=
    Finset.exists_min_image candidates (fun H => (H : Set B).ncard) hne
  obtain ⟨hKn, hKbot⟩ := (hmem K).mp hK
  refine ⟨K, hKn, hKbot, ?_⟩
  intro N hN hNK
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    by_contra hne
    have hlt : (N : Set B) ⊂ (K : Set B) :=
      lt_of_le_of_ne hNK (fun h => hne (SetLike.coe_injective h))
    exact (not_lt_of_ge (hmin N ((hmem N).mpr ⟨hN, hbot⟩)))
      (Set.ncard_lt_ncard hlt (Set.toFinite _))

theorem hasCommon_of_chiefLift {d : ℕ} {A B : Type u} [Group A] [Group B]
    [Finite A] [Finite B] (step : ChiefLift.{u} d)
    (goodA : Good d A) (goodB : Good d B) : HasCommon d A B := by
  suffices claim : ∀ n (T : Type u) [Group T] [Finite T],
      Nat.card T = n → Good d T → HasCommon d A T by
    exact claim _ B rfl goodB
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T _ _ hcard goodT
    by_cases hT : (⊤ : Subgroup T) = ⊥
    · refine ⟨A, ‹Group A›, ‹Finite A›, goodA, ⟨MonoidHom.id A, fun x => ⟨x, rfl⟩⟩,
        ⟨1, ?_⟩⟩
      intro t
      have ht : t ∈ (⊥ : Subgroup T) := hT ▸ Subgroup.mem_top t
      exact ⟨1, (Subgroup.mem_bot.mp ht).symm⟩
    · obtain ⟨K, hKn, hK, hmin⟩ := exists_chief hT
      let _ := hKn
      let Q := T ⧸ K
      let p : T →* Q := QuotientGroup.mk' K
      have hp : Function.Surjective p := QuotientGroup.mk'_surjective K
      have hker : p.ker = K := QuotientGroup.ker_mk' K
      have hsmall : Nat.card Q < n := by
        rw [← hcard]
        by_contra! hle
        have hinj := (hp.bijective_of_nat_card_le hle).injective
        exact hK (hker.symm.trans ((MonoidHom.ker_eq_bot_iff p).mpr hinj))
      have goodQ := good_of_surjective p hp goodT
      obtain ⟨C, groupC, finiteC, goodC, ⟨f, hf⟩, ⟨g, hg⟩⟩ :=
        ih (Nat.card Q) hsmall Q rfl goodQ
      have lift := step C T Q goodC goodT goodQ g p hg hp (by simpa [hker] using hK)
        (fun N hN hle => by simpa [hker] using hmin N hN (by simpa [hker] using hle))
      obtain ⟨D, groupD, finiteD, goodD, ⟨k, hk⟩, ⟨l, hl⟩⟩ := lift
      exact ⟨D, groupD, finiteD, goodD, ⟨f.comp k, hf.comp hk⟩, ⟨l, hl⟩⟩

end ChiefFactorInduction

end

section

namespace PerfLocal

open Subgroup
open scoped commutatorElement

universe u

variable {D A B Q : Type u} [Group D] [Group A] [Group B] [Group Q]

private lemma surj_derived (p : D →* A) (hp : Function.Surjective p)
    (hA : commutator A = ⊤) :
    Function.Surjective (p.comp (commutator D).subtype) := by
  have hm : (commutator D).map p = ⊤ := by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hp, ← _root_.commutator_def, hA]
  intro a
  have ha : a ∈ (commutator D).map p := by rw [hm]; trivial
  obtain ⟨x, hx, hxa⟩ := ha
  exact ⟨⟨x, hx⟩, hxa⟩

private lemma derived_le_of_central (p : D →* A) (H : Subgroup D)
    (hc : p.ker ≤ center D) (hp : Function.Surjective (p.comp H.subtype)) :
    commutator D ≤ H := by
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro x _ y _
  obtain ⟨a, ha⟩ := hp (p x)
  obtain ⟨b, hb⟩ := hp (p y)
  change p (a : D) = p x at ha
  change p (b : D) = p y at hb
  have hka : (a : D)⁻¹ * x ∈ p.ker := by simp [ha]
  have hkb : (b : D)⁻¹ * y ∈ p.ker := by simp [hb]
  have hc₁ : ⁅(a : D)⁻¹ * x, y⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr
      (Subgroup.mem_center_iff.mp (hc hka) y).symm
  have hc₂ : ⁅(a : D), (b : D)⁻¹ * y⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp (hc hkb) a)
  have heq : ⁅x, y⁆ = ⁅(a : D), (b : D)⁆ := calc
    ⁅x, y⁆ = ⁅(a : D) * ((a : D)⁻¹ * x), y⁆ := by simp
    _ = ⁅(a : D), y⁆ := by rw [commutatorElement_mul_left_eq_conj_mul, hc₁]; simp
    _ = ⁅(a : D), (b : D) * ((b : D)⁻¹ * y)⁆ := by simp
    _ = ⁅(a : D), (b : D)⁆ := by rw [commutatorElement_mul_right_eq_mul_conj, hc₂]; simp
  rw [heq]
  simpa [commutatorElement_def] using
      H.mul_mem (H.mul_mem (H.mul_mem a.property b.property) (H.inv_mem a.property))
        (H.inv_mem b.property)

theorem derived_cover_or_eq_top (p : D →* A) (q : D →* B)
    (α : A →* Q) (β : B →* Q) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (hjoint : ∀ x y : D, p x = p y → q x = q y → x = y)
    (hcompat : ∀ x, α (p x) = β (q x)) (hA : commutator A = ⊤)
    (hmin : ∀ N : Subgroup B, N.Normal → N ≤ β.ker → N = ⊥ ∨ N = β.ker) :
    p.ker ≤ center D ∨ commutator D = ⊤ := by
  by_cases hc : p.ker ≤ center D
  · exact Or.inl hc
  right
  let L : Subgroup D := ⁅p.ker, (⊤ : Subgroup D)⁆
  have hL : L ≤ p.ker := Subgroup.commutator_le_left _ _
  have hn : L.Normal := inferInstance
  have hmap_le : L.map q ≤ β.ker := by
    rintro _ ⟨z, hz, rfl⟩
    change β (q z) = 1
    rw [← hcompat z, show p z = 1 from hL hz, map_one]
  have hmap : L.map q = β.ker := by
    rcases hmin _ (hn.map q hq) hmap_le with hzero | heq
    · exfalso
      apply hc
      apply Subgroup.commutator_top_right_eq_bot_iff_le_center.mp
      apply eq_bot_iff.mpr
      intro z hz
      have hqz : q z ∈ L.map q := ⟨z, hz, rfl⟩
      rw [hzero, Subgroup.mem_bot] at hqz
      exact Subgroup.mem_bot.mpr (hjoint z 1
        ((show p z = 1 from hL hz).trans p.map_one.symm) (hqz.trans q.map_one.symm))
    · exact heq
  have hKL : p.ker ≤ L := by
    intro x hx
    have hqx : q x ∈ β.ker := by
      change β (q x) = 1
      rw [← hcompat x, show p x = 1 from hx, map_one]
    rw [← hmap] at hqx
    obtain ⟨y, hy, hqy⟩ := hqx
    have hxy : y = x := hjoint y x
      ((show p y = 1 from hL hy).trans (show p x = 1 from hx).symm) hqy
    simpa [hxy] using hy
  apply top_unique
  intro x _
  obtain ⟨y, hy⟩ := surj_derived p hp hA (p x)
  change p (y : D) = p x at hy
  have hk : (y : D)⁻¹ * x ∈ p.ker := by simp [hy]
  have hm : L ≤ commutator D := by
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mono le_top le_rfl
  simpa using (commutator D).mul_mem y.property (hm (hKL hk))

theorem aligned_compatible_cover [Finite A] [Finite B] {d : ℕ}
    (α : A →* Q) (β : B →* Q) (hA : commutator A = ⊤)
    (hB : commutator B = ⊤)
    (hmin : ∀ N : Subgroup B, N.Normal → N ≤ β.ker → N = ⊥ ∨ N = β.ker)
    (a : Fin d → A) (b : Fin d → B)
    (ha : closure (Set.range a) = ⊤) (hb : closure (Set.range b) = ⊤)
    (hab : ∀ i, α (a i) = β (b i)) :
    ∃ (C : Type u) (gC : Group C) (_ : Finite C),
      letI := gC
      _root_.commutator C = ⊤ ∧ (∃ c : Fin d → C, closure (Set.range c) = ⊤) ∧
      ∃ (r : C →* A) (s : C →* B), Function.Surjective r ∧ Function.Surjective s ∧
        α.comp r = β.comp s := by
  classical
  let t : Fin d → A × B := fun i => (a i, b i)
  let S : Subgroup (A × B) := closure (Set.range t)
  let p₀ : A × B →* A := MonoidHom.fst A B
  let q₀ : A × B →* B := MonoidHom.snd A B
  let p := p₀.comp S.subtype
  let q := q₀.comp S.subtype
  have hp : Function.Surjective p := by
    have hmap : S.map p₀ = ⊤ := by
      change (closure (Set.range t)).map p₀ = ⊤
      rw [MonoidHom.map_closure, ← Set.range_comp]
      exact ha
    intro x
    have hx : x ∈ S.map p₀ := by rw [hmap]; trivial
    obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨⟨z, hz⟩, hzx⟩
  have hq : Function.Surjective q := by
    have hmap : S.map q₀ = ⊤ := by
      change (closure (Set.range t)).map q₀ = ⊤
      rw [MonoidHom.map_closure, ← Set.range_comp]
      exact hb
    intro x
    have hx : x ∈ S.map q₀ := by rw [hmap]; trivial
    obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨⟨z, hz⟩, hzx⟩
  have hjoint : ∀ x y : S, p x = p y → q x = q y → x = y := by
    intro x y hpq hqq
    exact Subtype.ext (Prod.ext hpq hqq)
  let E := (α.comp p₀).eqLocus (β.comp q₀)
  have hSE : S ≤ E := (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hab i)
  have hcompat (x : S) : α (p x) = β (q x) := hSE x.property
  rcases derived_cover_or_eq_top p q α β hp hq hjoint hcompat hA hmin with hc | htop
  · let C := commutator S
    let r := p.comp C.subtype
    let s := q.comp C.subtype
    have hr : Function.Surjective r := surj_derived p hp hA
    have hs : Function.Surjective s := surj_derived q hq hB
    have transfer (H : Subgroup C) (h : Function.Surjective (r.comp H.subtype)) : H = ⊤ := by
      have hm : Function.Surjective (p.comp (H.map C.subtype).subtype) := by
        intro x
        obtain ⟨y, hy⟩ := h x
        exact ⟨⟨y.val.val, ⟨y.val, y.property, rfl⟩⟩, hy⟩
      have hle : C ≤ H.map C.subtype := derived_le_of_central p _ hc hm
      apply top_unique
      intro x _
      obtain ⟨y, hy, hxy⟩ := hle x.property
      rwa [← C.subtype_injective hxy]
    have hperf : commutator C = ⊤ := transfer _ (surj_derived r hr hA)
    let c : Fin d → C := fun i => Classical.choose (hr (a i))
    have hrc (i : Fin d) : r (c i) = a i := Classical.choose_spec (hr (a i))
    refine ⟨C, inferInstance, inferInstance, hperf, ⟨c, transfer _ ?_⟩, r, s, hr, hs, ?_⟩
    have hmap : (closure (Set.range c)).map r = ⊤ := by
      rw [MonoidHom.map_closure, ← Set.range_comp, show r ∘ c = a from funext hrc, ha]
    intro x
    have hx : x ∈ (closure (Set.range c)).map r := by rw [hmap]; trivial
    obtain ⟨y, hy, hyx⟩ := hx
    exact ⟨⟨y, hy⟩, hyx⟩
    exact MonoidHom.ext fun x => hcompat x.val
  · let c : Fin d → S := fun i => ⟨t i, subset_closure (Set.mem_range_self i)⟩
    refine ⟨S, inferInstance, inferInstance, htop, ⟨c, ?_⟩, p, q, hp, hq, MonoidHom.ext hcompat⟩
    apply top_unique
    intro x _
    have hm : (closure (Set.range c)).map S.subtype = S := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      rfl
    have hx : x.val ∈ (closure (Set.range c)).map S.subtype := by rw [hm]; exact x.property
    obtain ⟨y, hy, hxy⟩ := hx
    rwa [← S.subtype_injective hxy]

theorem aligned_common_cover [Finite A] [Finite B] {d : ℕ}
    (α : A →* Q) (β : B →* Q) (hA : commutator A = ⊤)
    (hB : commutator B = ⊤)
    (hmin : ∀ N : Subgroup B, N.Normal → N ≤ β.ker → N = ⊥ ∨ N = β.ker)
    (a : Fin d → A) (b : Fin d → B)
    (ha : closure (Set.range a) = ⊤) (hb : closure (Set.range b) = ⊤)
    (hab : ∀ i, α (a i) = β (b i)) :
    ∃ (C : Type u) (gC : Group C) (_ : Finite C),
      letI := gC
      _root_.commutator C = ⊤ ∧ (∃ c : Fin d → C, closure (Set.range c) = ⊤) ∧
      ∃ (r : C →* A) (s : C →* B), Function.Surjective r ∧ Function.Surjective s := by
  obtain ⟨C, gC, fC, hC, hc, r, s, hr, hs, _⟩ :=
    aligned_compatible_cover α β hA hB hmin a b ha hb hab
  exact ⟨C, gC, fC, hC, hc, r, s, hr, hs⟩


end PerfLocal



end

section

/-! Finite common covers come from matching generators across chief quotients. -/
namespace PerfectTowerConstruction

theorem common_covers : FiniteProfiniteInputs.H1 := by
  classical
  intro d _ A B _ _ _ _ goodA goodB
  apply ChiefFactorInduction.hasCommon_of_chiefLift (goodA := goodA) (goodB := goodB)
  intro A B Q _ _ _ _ _ _ hA hB hQ α β hα hβ _ hmin
  obtain ⟨sa,hsa,hsga⟩ := hA.2
  obtain ⟨a,ha⟩ := padded_tuple sa hsa hsga
  obtain ⟨sb,hsb,hsgb⟩ := hB.2
  obtain ⟨b₀,hb₀⟩ := padded_tuple sb hsb hsgb
  have hq : Subgroup.closure (Set.range (α ∘ a)) = ⊤ := by
    rw [Set.range_comp, ← α.map_closure, ha, Subgroup.map_top_of_surjective _ hα]
  obtain ⟨b,hb,hab⟩ := GeneratingTupleLift.lifting β hβ b₀ hb₀ (α ∘ a) hq
  obtain ⟨C,cG,cF,hC,⟨c,hc⟩,p,q,hp,hq⟩ :=
    PerfLocal.aligned_common_cover α β hA.1 hB.1 hmin a b ha hb (fun i => (congrFun hab i).symm)
  exact ⟨C,cG,cF,⟨hC, Finset.univ.image c, (Finset.card_image_le.trans (by simp)), by
    simpa [Finset.coe_image, Set.image_univ] using hc⟩, ⟨p,hp⟩, ⟨q,hq⟩⟩

theorem universal_of_uniform_width (width : FiniteProfiniteInputs.H2) :
    OMA.R_arxiv_2309_16252_R3.H1 :=
  FiniteProfiniteInputs.main common_covers width

end PerfectTowerConstruction

end

section

/-!
# Finite word tests for a dense abstractly perfect subgroup

For a fixed profinite group, test its discrete finite quotients using generating
tuples whose entries equal evaluations of commutator words. The words may vary
from one quotient to another; their menu and the tuple length must be uniform
for that profinite group. Compactness first chooses consistent words and then
chooses a generating tuple in the profinite group satisfying those words exactly.

This addresses Conjecture B2 of Nikolov, https://arxiv.org/abs/2309.16252 .
The distinction from the proved profinite universality statement B1 is explained in
Pagano and Shusterman, Remark 7.14, https://arxiv.org/html/2609.30200v1#S7 .
-/
namespace FiniteWordTest

/-- Fixed finite word relations and generation can be tested in the open normal quotients. -/
def H1 : Prop :=
  ∀ (P : ProfiniteGrp.{0}) (n : ℕ) (w : Fin n → commutator (FreeGroup (Fin n))),
    (∀ U : OpenNormalSubgroup P, ∃ q : Fin n → (P ⧸ U.toSubgroup),
      Function.Surjective (FreeGroup.lift q) ∧ ∀ i, FreeGroup.lift q (w i).val = q i) →
    ∃ f : FreeGroup (Fin n) →* P, DenseRange f ∧ ∀ i, f (w i).val = f (FreeGroup.of i)

/-- A finite menu that succeeds in every quotient admits one consistent selection. -/
def H2 : Prop :=
  ∀ (P : ProfiniteGrp.{0}) (n : ℕ) (W : Finset (commutator (FreeGroup (Fin n)))),
    (∀ U : OpenNormalSubgroup P, ∃ q : Fin n → (P ⧸ U.toSubgroup),
      Function.Surjective (FreeGroup.lift q) ∧ ∀ i, ∃ w ∈ W, FreeGroup.lift q w.val = q i) →
    ∃ w : Fin n → commutator (FreeGroup (Fin n)), ∀ U : OpenNormalSubgroup P, ∃ q : Fin n → (P ⧸ U.toSubgroup),
      Function.Surjective (FreeGroup.lift q) ∧ ∀ i, FreeGroup.lift q (w i).val = q i

/-- The open finite-quotient assertion. The size and words may depend on P. -/
def H3 : Prop :=
  ∀ P : ProfiniteGrp.{0},
    (∃ s : Finset P, Dense (Subgroup.closure (s : Set P) : Set P)) →
    commutator P = ⊤ →
    ∃ (n : ℕ) (W : Finset (commutator (FreeGroup (Fin n)))), ∀ U : OpenNormalSubgroup P, ∃ q : Fin n → (P ⧸ U.toSubgroup),
      Function.Surjective (FreeGroup.lift q) ∧ ∀ i, ∃ w ∈ W, FreeGroup.lift q w.val = q i

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2309_16252_R3.H2 := by
  intro compactness consistent menus P hgen hperf
  obtain ⟨n,W,hm⟩ := menus P hgen hperf
  obtain ⟨w,hw⟩ := consistent P n W hm
  obtain ⟨f,hd,he⟩ := compactness P n w hw
  let g := f.rangeRestrict
  have hs : Function.Surjective g := f.rangeRestrict_surjective
  refine ⟨f.range, hd, Group.fg_of_surjective hs, ?_⟩
  apply top_unique
  rw [← MonoidHom.range_eq_top.mpr hs, MonoidHom.range_eq_map (f := g),
    ← FreeGroup.closure_range_of (Fin n), g.map_closure, Subgroup.closure_le]
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  have hi : g (FreeGroup.of i) = g (w i).val := Subtype.ext (he i).symm
  rw [hi, ← show (commutator (FreeGroup (Fin n))).map g = commutator f.range by
    rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hs, commutator_def]]
  exact ⟨_,(w i).property,rfl⟩

end FiniteWordTest

end

section

namespace QuotientTupleCompactness

theorem exists_quotient_tuple (P : ProfiniteGrp) {n : ℕ}
    (S : (U : OpenNormalSubgroup P) → (Fin n → P ⧸ U.toSubgroup) → Prop)
    (hmono : ∀ {U V : OpenNormalSubgroup P} (h : U ≤ V) (q : Fin n → P ⧸ U.toSubgroup),
      S U q → S V (fun i => QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id P) h (q i)))
    (hne : ∀ U, ∃ q, S U q) :
    ∃ t : Fin n → P, ∀ U, S U (fun i => QuotientGroup.mk' U.toSubgroup (t i)) := by
  let T (U : OpenNormalSubgroup P) : Set (Fin n → P) :=
    {t | S U (fun i => QuotientGroup.mk' U.toSubgroup (t i))}
  have hclosed (U : OpenNormalSubgroup P) : IsClosed (T U) := by
    let : DiscreteTopology (P ⧸ U.toSubgroup) :=
      inferInstanceAs (DiscreteTopology (P ⧸ U.toOpenSubgroup.toSubgroup))
    have hc : Continuous (fun t : Fin n → P => fun i => QuotientGroup.mk' U.toSubgroup (t i)) :=
      continuous_pi fun i => QuotientGroup.continuous_mk.comp (continuous_apply i)
    exact (isClosed_discrete {q | S U q}).preimage hc
  have hnest {U V : OpenNormalSubgroup P} (h : U ≤ V) : T U ⊆ T V := by
    intro t ht
    exact hmono h (fun i => QuotientGroup.mk' U.toSubgroup (t i)) ht
  have hnonempty (U : OpenNormalSubgroup P) : (T U).Nonempty := by
    obtain ⟨q, hq⟩ := hne U
    have hs (i : Fin n) : ∃ x : P, QuotientGroup.mk' U.toSubgroup x = q i :=
      QuotientGroup.mk'_surjective _ (q i)
    choose t ht using hs
    exact ⟨t, show S U (fun i => QuotientGroup.mk' U.toSubgroup (t i)) from
      (funext ht).symm ▸ hq⟩
  let : Nonempty (OpenNormalSubgroup P) :=
    ⟨{ toOpenSubgroup := ⟨⊤, isOpen_univ⟩ }⟩
  have hd : Directed (· ⊇ ·) T :=
    fun U V => ⟨U ⊓ V, hnest inf_le_left, hnest inf_le_right⟩
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    T hd hnonempty (fun U => (hclosed U).isCompact) hclosed
  exact ⟨t, Set.mem_iInter.mp ht⟩

end QuotientTupleCompactness



end

section

namespace PerfectDensity

/-- A subgroup of a profinite group is dense if it surjects onto every quotient
by an open normal subgroup. -/
theorem dense_of_quotient_surjective (P : ProfiniteGrp) (S : Subgroup P)
    (h : ∀ U : OpenNormalSubgroup P,
      Function.Surjective (fun s : S => QuotientGroup.mk' U.toSubgroup s.1)) :
    Dense (S : Set P) := by
  apply dense_iff_inter_open.mpr
  intro V hV hVne
  obtain ⟨x, hx⟩ := hVne
  let W : Set P := (fun z : P => x * z) ⁻¹' V
  have hW : IsOpen W := hV.preimage (continuous_const.mul continuous_id)
  have h1 : 1 ∈ W := by simpa [W] using hx
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1
  obtain ⟨s, hs⟩ := h U (QuotientGroup.mk' U.toSubgroup x)
  have hmem : x⁻¹ * s.1 ∈ (U : Set P) := QuotientGroup.eq.mp hs.symm
  have hsV : s.1 ∈ V := by
    have hw : x * (x⁻¹ * s.1) ∈ V := hU hmem
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hw
  exact ⟨s.1, hsV, s.2⟩

/-- Quotients by open normal subgroups separate points of a profinite group. -/
theorem eq_of_quotient_eq (P : ProfiniteGrp) {x y : P}
    (h : ∀ U : OpenNormalSubgroup P,
      QuotientGroup.mk' U.toSubgroup x = QuotientGroup.mk' U.toSubgroup y) :
    x = y := by
  by_contra hxy
  have hz : (1 : P) ∈ ({x⁻¹ * y} : Set P)ᶜ := by
    refine Set.mem_compl_singleton_iff.mpr ?_
    intro heq
    exact hxy (inv_mul_eq_one.mp heq.symm)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_compl_singleton hz
  have hmem : x⁻¹ * y ∈ (U : Set P) := QuotientGroup.eq.mp (h U)
  exact hU hmem rfl

end PerfectDensity

end

section

namespace FiniteWordTest

private theorem lift_natural {ι G H : Type*} [Group G] [Group H]
    (f : G →* H) (q : ι → G) (a : FreeGroup ι) :
    f (FreeGroup.lift q a) = FreeGroup.lift (fun i => f (q i)) a :=
  FreeGroup.lift_unique (f.comp (FreeGroup.lift q)) (fun i => by simp)

theorem h1_checked : H1 := by
  intro P n w hw
  let S (U : OpenNormalSubgroup P) (q : Fin n → P ⧸ U.toSubgroup) : Prop :=
    Function.Surjective (FreeGroup.lift q) ∧ ∀ i, FreeGroup.lift q (w i).val = q i
  have hmono {U V : OpenNormalSubgroup P} (h : U ≤ V) (q : Fin n → P ⧸ U.toSubgroup)
      (hq : S U q) :
      S V (fun i => QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id P) h (q i)) := by
    let f := QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id P) h
    change S V (fun i => f (q i))
    constructor
    · intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective V.toSubgroup y
      obtain ⟨a, ha⟩ := hq.1 (QuotientGroup.mk' U.toSubgroup x)
      exact ⟨a, by rw [← lift_natural, ha]; rfl⟩
    · intro i
      rw [← lift_natural, hq.2 i]
  obtain ⟨t, ht⟩ := QuotientTupleCompactness.exists_quotient_tuple P S (fun h q => hmono h q) hw
  refine ⟨FreeGroup.lift t, ?_, ?_⟩
  · apply PerfectDensity.dense_of_quotient_surjective P (FreeGroup.lift t).range
    intro U y
    obtain ⟨a, ha⟩ := (ht U).1 y
    refine ⟨⟨FreeGroup.lift t a, ⟨a, rfl⟩⟩, ?_⟩
    exact (lift_natural (QuotientGroup.mk' U.toSubgroup) t a).trans ha
  · intro i
    rw [FreeGroup.lift_apply_of]
    apply PerfectDensity.eq_of_quotient_eq P
    intro U
    exact (lift_natural (QuotientGroup.mk' U.toSubgroup) t (w i).val).trans ((ht U).2 i)

end FiniteWordTest




end

section

/-! A finite menu of commutator words can be fixed across every open normal quotient. -/
namespace PerfectWordMenu

theorem consistent_words : FiniteWordTest.H2 := by
  classical
  intro P n W h
  let T := Fin n → ↥W
  let F (U : OpenNormalSubgroup P) : Set T :=
    {w | ∃ q : Fin n → (P ⧸ U.toSubgroup), Function.Surjective (FreeGroup.lift q) ∧
      ∀ i, FreeGroup.lift q (w i).val.val = q i}
  have nonempty (U : OpenNormalSubgroup P) : (F U).Nonempty := by
    obtain ⟨q,hq,hw⟩ := h U
    choose w hmem he using hw
    exact ⟨fun i => ⟨w i,hmem i⟩,q,hq,he⟩
  have mono {U V : OpenNormalSubgroup P} (hu : U ≤ V) : F U ⊆ F V := by
    rintro w ⟨q,hq,hw⟩
    let f := QuotientGroup.map U.toSubgroup V.toSubgroup (MonoidHom.id P) hu
    have onto : Function.Surjective f := by
      intro y
      obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective V.toSubgroup y
      exact ⟨QuotientGroup.mk' U.toSubgroup z,rfl⟩
    have he : FreeGroup.lift (f ∘ q) = f.comp (FreeGroup.lift q) :=
      FreeGroup.ext_hom _ _ (fun i => by simp)
    exact ⟨f ∘ q, he ▸ onto.comp hq, fun i => by rw [he]; exact congrArg f (hw i)⟩
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  let : Nonempty (OpenNormalSubgroup P) := ⟨{toOpenSubgroup := ⟨⊤,isOpen_univ⟩}⟩
  have directed : Directed (· ⊇ ·) F :=
    fun U V => ⟨U ⊓ V, mono inf_le_left, mono inf_le_right⟩
  obtain ⟨w,hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
    directed nonempty (fun U => (F U).toFinite.isCompact) (fun U => isClosed_discrete _)
  exact ⟨fun i => (w i).val,Set.mem_iInter.mp hw⟩

end PerfectWordMenu

end

section

universe u

theorem generating_commutator_words (G : Type u) [Group G] (hfg : Group.FG G)
    (hp : commutator G = ⊤) :
    ∃ (n : ℕ) (g : Fin n → G) (w : Fin n → commutator (FreeGroup (Fin n))),
      Function.Surjective (FreeGroup.lift g) ∧ ∀ i, FreeGroup.lift g (w i).val = g i := by
  classical
  obtain ⟨T, hT, hfin⟩ := Group.fg_iff.mp hfg
  let := hfin.fintype
  let e := (Fintype.equivFin T).symm
  let g : Fin (Fintype.card T) → G := fun i => (e i).val
  let π := FreeGroup.lift g
  have hg : Set.range g = T := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e i).property
    · intro hy
      exact ⟨e.symm ⟨y, hy⟩, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  have hπ : Function.Surjective π := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← hT]
    apply (Subgroup.closure_le π.range).2
    intro y hy
    have hy' : y ∈ Set.range g := hg.symm ▸ hy
    obtain ⟨i, rfl⟩ := hy'
    exact ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩
  have hmap : Subgroup.map π (commutator (FreeGroup (Fin (Fintype.card T)))) = ⊤ := by
    rw [commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective π hπ, ← commutator_def, hp]
  have hw (i : Fin (Fintype.card T)) :
      ∃ w : commutator (FreeGroup (Fin (Fintype.card T))), π w.val = g i := by
    have hi : g i ∈ Subgroup.map π (commutator (FreeGroup (Fin (Fintype.card T)))) := by
      rw [hmap]
      exact Subgroup.mem_top _
    obtain ⟨v, hv, hvi⟩ := Subgroup.mem_map.mp hi
    exact ⟨⟨v, hv⟩, hvi⟩
  choose w hword using hw
  exact ⟨_, g, w, hπ, hword⟩

theorem finite_words_of_dense_subgroup (P : ProfiniteGrp.{u}) (S : Subgroup P)
    (hd : Dense (S : Set P)) (hfg : Group.FG S) (hp : commutator S = ⊤) :
    ∃ (n : ℕ) (w : Fin n → commutator (FreeGroup (Fin n))),
      ∀ U : OpenNormalSubgroup P, ∃ q : Fin n → (P ⧸ U.toSubgroup),
        Function.Surjective (FreeGroup.lift q) ∧
          ∀ i, FreeGroup.lift q (w i).val = q i := by
  obtain ⟨n, g, w, hπ, hword⟩ := generating_commutator_words S hfg hp
  let π := FreeGroup.lift g
  refine ⟨_, w, ?_⟩
  intro U
  let f := QuotientGroup.mk' U.toSubgroup
  let r := f.comp S.subtype
  have hval : DenseRange (Subtype.val : S → P) := by
    change Dense (Set.range (Subtype.val : S → P))
    convert hd using 1
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
  have hr : DenseRange r :=
    (QuotientGroup.mk'_surjective U.toSubgroup).denseRange.comp hval
      QuotientGroup.continuous_mk
  have : DiscreteTopology (P ⧸ U.toSubgroup) :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  have hsur : Function.Surjective r := by
    apply Set.range_eq_univ.mp
    rw [← (isClosed_discrete (Set.range r)).closure_eq]
    exact hr.closure_eq
  let q := r ∘ g
  have hlift : FreeGroup.lift q = r.comp π := by
    apply FreeGroup.ext_hom
    intro i
    simp [q, π]
  refine ⟨q, ?_, ?_⟩
  · rw [hlift]
    exact hsur.comp hπ
  · intro i
    rw [hlift]
    exact congrArg r (hword i)


end

section

theorem finite_menu_of_abstract_universality :
    (type_of% @OMA.S_arxiv_2309_16252.main) →
      FiniteWordTest.H3 := by
  classical
  intro A P hgen hperf
  obtain ⟨s, hs⟩ := hgen
  let d := max 2 s.card
  obtain ⟨Γ, gΓ, hfg, hp, universal⟩ := A d (le_max_left _ _)
  let : Group Γ := gΓ
  obtain ⟨n, g, w, hsur, hw⟩ := generating_commutator_words Γ hfg hp
  refine ⟨n, Finset.univ.image w, ?_⟩
  intro U
  let Q := P ⧸ U.toSubgroup
  let f := QuotientGroup.mk' U.toSubgroup
  have hfs : Function.Surjective f := QuotientGroup.mk'_surjective U.toSubgroup
  have : DiscreteTopology Q := QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen
  have : Finite Q := finite_of_compact_of_discrete
  have hQ : commutator Q = ⊤ := by
    have htop := Subgroup.map_top_of_surjective f hfs
    rw [commutator_def, ← htop, ← Subgroup.map_commutator, ← commutator_def, hperf]
  have hclosure : Subgroup.closure ((s.image f : Finset Q) : Set Q) = ⊤ := by
    let S := Subgroup.closure (s : Set P)
    have hS : DenseRange (Subtype.val : S → P) := by
      change Dense (Set.range (Subtype.val : S → P))
      convert hs using 1
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact x.property
      · intro hy
        exact ⟨⟨y, hy⟩, rfl⟩
    let r := f.comp S.subtype
    have hr : DenseRange r := hfs.denseRange.comp hS QuotientGroup.continuous_mk
    have hrs : Function.Surjective r := by
      apply Set.range_eq_univ.mp
      rw [← (isClosed_discrete (Set.range r)).closure_eq]
      exact hr.closure_eq
    rw [Finset.coe_image, ← f.map_closure]
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := hrs y
    exact ⟨x.val, x.property, rfl⟩
  obtain ⟨a, ha⟩ := universal Q hQ
    ⟨s.image f, Finset.card_image_le.trans (le_max_right _ _), hclosure⟩
  let q := a ∘ g
  have hlift : FreeGroup.lift q = a.comp (FreeGroup.lift g) := by
    apply FreeGroup.ext_hom
    intro i
    simp [q]
  refine ⟨q, ?_, ?_⟩
  · rw [hlift]
    exact ha.comp hsur
  · intro i
    refine ⟨w i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [hlift]
    exact congrArg a (hw i)



end

namespace NikolovCriteria

/-- Abstract universality supplies all the finite quotient tests for each P. -/
theorem dense_subgroup_of_universality (h : type_of% @OMA.S_arxiv_2309_16252.main) :
    OMA.R_arxiv_2309_16252_R3.H2 :=
  FiniteWordTest.main FiniteWordTest.h1_checked PerfectWordMenu.consistent_words
    (finite_menu_of_abstract_universality h)

/-- The only external input to this equivalence is finite uniform commutator width. -/
theorem conjectureA_iff_B2 (width : FiniteProfiniteInputs.H2) :
    (type_of% @OMA.S_arxiv_2309_16252.main) ↔ OMA.R_arxiv_2309_16252_R3.H2 :=
  ⟨dense_subgroup_of_universality,
    OMA.R_arxiv_2309_16252_R3.main (PerfectTowerConstruction.universal_of_uniform_width width)⟩

/-- Uniform finite word menus characterize the dense-subgroup conjecture. -/
theorem conjectureB2_iff_finite_word_test :
    OMA.R_arxiv_2309_16252_R3.H2 ↔ FiniteWordTest.H3 := by
  classical
  refine ⟨?_,FiniteWordTest.main FiniteWordTest.h1_checked PerfectWordMenu.consistent_words⟩
  intro h P hg hp
  obtain ⟨S,hd,hfg,hs⟩ := h P hg hp
  obtain ⟨n,w,hw⟩ := finite_words_of_dense_subgroup P S hd hfg hs
  refine ⟨n,Finset.univ.image w,?_⟩
  intro U
  obtain ⟨q,hq,he⟩ := hw U
  exact ⟨q,hq,fun i => ⟨w i,Finset.mem_image_of_mem w (Finset.mem_univ i),he i⟩⟩

end NikolovCriteria
#print axioms NikolovCriteria.conjectureB2_iff_finite_word_test
#print axioms GeneratingTupleLift.lifting
#print axioms PerfectTowerConstruction.common_covers
#print axioms PerfectTowerConstruction.universal_of_uniform_width
#print axioms NikolovCriteria.dense_subgroup_of_universality
#print axioms NikolovCriteria.conjectureA_iff_B2
