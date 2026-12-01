import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite

namespace PTAS

def move {n : ℕ} (π : Equiv.Perm (Fin n)) (u t : Fin n) : Equiv.Perm (Fin n) :=
  match n with
  | 0 => π
  | _ + 1 => (π.trans (finSuccEquiv' (π u))).trans (finSuccEquiv' t).symm

@[simp] theorem move_apply_self {n : ℕ} (π : Equiv.Perm (Fin n)) (u t : Fin n) :
    move π u t u = t := by
  cases n with
  | zero => exact u.elim0
  | succ n => simp [move]

theorem move_lt_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (u t : Fin n)
    {a b : Fin n} (ha : a ≠ u) (hb : b ≠ u) :
    move π u t a < move π u t b ↔ π a < π b := by
  cases n with
  | zero => exact u.elim0
  | succ n =>
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (π.injective.ne ha)
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (π.injective.ne hb)
    simp [move, ← hi, ← hj]

theorem exists_move_iff {n : ℕ} (π σ : Equiv.Perm (Fin n)) (u : Fin n) :
    (∃ t, move π u t = σ) ↔
      ∀ a b, a ≠ u → b ≠ u → (π a < π b ↔ σ a < σ b) := by
  constructor
  · rintro ⟨t, rfl⟩ a b ha hb
    exact (move_lt_iff π u t ha hb).symm
  · intro h
    let t := σ u
    let m := move π u t
    have hm : m u = t := move_apply_self _ _ _
    have hne (x : {r : Fin n // r ≠ t}) : m.symm x.val ≠ u := by
      intro e
      exact x.property ((m.symm_apply_eq.mp e).trans hm)
    let f (x : {r : Fin n // r ≠ t}) : {r : Fin n // r ≠ t} :=
      ⟨σ (m.symm x.val), σ.injective.ne (hne x)⟩
    have hf : StrictMono f := by
      intro x y hxy
      apply (h _ _ (hne x) (hne y)).mp
      apply (move_lt_iff π u t (hne x) (hne y)).mp
      change m (m.symm x.val) < m (m.symm y.val)
      simpa using hxy
    refine ⟨t, Equiv.ext fun a => ?_⟩
    by_cases ha : a = u
    · subst a; exact hm
    · have hma : m a ≠ t := hm ▸ m.injective.ne ha
      have he := congrArg Subtype.val (congrFun hf.eq_id ⟨m a, hma⟩)
      change σ (m.symm (m a)) = m a at he
      simpa using he.symm
end PTAS

#print axioms PTAS.move
#print axioms PTAS.exists_move_iff
