import Mathlib

/-! Every collision-free cyclic traversal of a labeled polygon preserves or reverses orientation. -/
namespace SheehanOrientation

private theorem advance_all (m : ℕ) (P : Fin (m+3) → Prop) (base : P 0)
    (step : ∀ i, P i → P (i+1)) : ∀ i, P i := by
  intro i
  induction i using Fin.induction with
  | zero => exact base
  | succ j ih =>
    have h : j.castSucc + 1 = j.succ := by
      apply Fin.ext
      rw [Fin.val_add]
      have h1 : (1 : Fin (m+3)).val = 1 := by rfl
      rw [h1, Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by omega)]
    exact h ▸ step j.castSucc ih

theorem orientation (m : ℕ) (e : Fin (m+3) ≃ Fin (m+3))
    (rim : ∀ i, e (i+1) = e i+1 ∨ e i = e (i+1)+1) :
    (∀ i, e (i+1) = e i+1) ∨ (∀ i, e i = e (i+1)+1) := by
  have noBack (i : Fin (m+3)) : e ((i+1)+1) ≠ e i := by
    intro hh
    have h : (1+1 : Fin (m+3)) = 0 := by
      have hh' := e.injective hh
      rw [add_assoc] at hh'
      exact add_left_cancel (by simpa using hh' : i + (1+1) = i + 0)
    have h' := congrArg Fin.val h
    change 2 % (m+3) = 0 at h'
    rw [Nat.mod_eq_of_lt (by omega)] at h'
    omega
  rcases rim 0 with h | h
  · left
    refine advance_all m (fun i => e (i+1) = e i+1) h ?_
    intro i hi
    rcases rim (i+1) with hn | hn
    · exact hn
    · exact (noBack i (add_right_cancel (hn.symm.trans hi))).elim
  · right
    refine advance_all m (fun i => e i = e (i+1)+1) h ?_
    intro i hi
    rcases rim (i+1) with hn | hn
    · exact (noBack i (hn.trans hi.symm)).elim
    · exact hn
end SheehanOrientation

#print axioms SheehanOrientation.orientation