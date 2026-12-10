import Mathlib
import Mathlib.Order.KonigLemma

/-! Compatible epimorphisms satisfying fixed commutator relations in a finite group tower. -/

namespace PerfectTower

private def down {A : ℕ → Type*} (q : ∀ k, A (k+1) → A k) {i j : ℕ} (h : i ≤ j) :
    A j → A i :=
  Nat.leRecOn (C := fun k => A k → A i) h (fun {k} g x => g (q k x)) id

private theorem down_refl {A : ℕ → Type*} (q : ∀ k, A (k+1) → A k) (i : ℕ) (x : A i) :
    down q (le_refl i) x = x := by
  simp [down, Nat.leRecOn_self]

private theorem down_succ {A : ℕ → Type*} (q : ∀ k, A (k+1) → A k) {i j : ℕ} (h : i ≤ j)
    (x : A (j+1)) : down q (Nat.le.step h) x = down q h (q j x) := by
  unfold down
  rw [Nat.leRecOn_succ h]

private theorem down_trans {A : ℕ → Type*} (q : ∀ k, A (k+1) → A k) {i j k : ℕ}
    (e : i ≤ j) (g : j ≤ k) (x : A k) :
    down q e (down q g x) = down q (e.trans g) x := by
  induction k, g using Nat.le_induction with
  | base => rw [down_refl]
  | succ k hk ih =>
    rw [down_succ q hk, show down q (e.trans (Nat.le.step hk)) x =
        down q (e.trans hk) (q k x) from down_succ q (e.trans hk) x]
    exact ih (q k x)

/-- Nonempty finite levels admit a compatible sequence for any specified bonding functions. -/
theorem compatible {A : ℕ → Type*} [∀ k, Finite (A k)] [∀ k, Nonempty (A k)]
    (q : ∀ k, A (k+1) → A k) : ∃ a : ∀ k, A k, ∀ k, q k (a (k+1)) = a k := by
  obtain ⟨a,ha⟩ := exists_seq_forall_proj_of_forall_finite (α := A) (down q)
    (fun {_} x => down_refl q _ x) (fun {_ _ _} h g x => down_trans q h g x)
    (fun _ _ => Set.toFinite _)
  refine ⟨a, fun k => ?_⟩
  have h := ha (i := k) (j := k+1) (Nat.le_succ k)
  rwa [down_succ q (le_refl k), down_refl] at h

/-- Recurring witnesses to one finite word system yield compatible epimorphisms at every level,
even when epimorphisms between the sets of witnesses are unavailable. -/
theorem coherent_words {n : ℕ} (w : Fin n → commutator (FreeGroup (Fin n)))
    (T : ℕ → FiniteGrp.{0}) (q : ∀ k, T (k+1) →* T k)
    (hq : ∀ k, Function.Surjective (q k))
    (often : ∀ k, ∃ m ≥ k, ∃ f : FreeGroup (Fin n) →* T m,
      Function.Surjective f ∧ ∀ i, f (FreeGroup.of i) = f (w i).val) :
    ∃ f : (k : ℕ) → FreeGroup (Fin n) →* T k,
      (∀ k, Function.Surjective (f k)) ∧
      (∀ k i, f k (FreeGroup.of i) = f k (w i).val) ∧
      ∀ k, (q k).comp (f (k+1)) = f k := by
  let A (k : ℕ) := {f : FreeGroup (Fin n) →* T k //
    Function.Surjective f ∧ ∀ i, f (FreeGroup.of i) = f (w i).val}
  let step (k : ℕ) (f : A (k+1)) : A k :=
    ⟨(q k).comp f.val, (hq k).comp f.property.1, fun i => congrArg (q k) (f.property.2 i)⟩
  have (k : ℕ) : Finite (FreeGroup (Fin n) →* T k) :=
    Finite.of_equiv (Fin n → T k) FreeGroup.lift
  have (k : ℕ) : Finite (A k) := Subtype.finite
  have (k : ℕ) : Nonempty (A k) := by
    obtain ⟨m,hm,f,hf,hw⟩ := often k
    exact ⟨down step hm ⟨f,hf,hw⟩⟩
  obtain ⟨a,h⟩ := compatible step
  exact ⟨fun k => (a k).val, fun k => (a k).property.1,
    fun k => (a k).property.2, fun k => congrArg Subtype.val (h k)⟩

end PerfectTower

#print axioms PerfectTower.compatible
#print axioms PerfectTower.coherent_words

