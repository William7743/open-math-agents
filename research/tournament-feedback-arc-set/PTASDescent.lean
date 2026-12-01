import Init

namespace PTASDescent

variable {α : Type u}

/-- Scan the supplied list in order and return its first strictly cheaper element. -/
def firstImprovement (cost : α → Nat) (bound : Nat) : List α → Option α
  | [] => none
  | y :: ys => if cost y < bound then some y else firstImprovement cost bound ys

theorem firstImprovement_some {cost : α → Nat} {bound : Nat} {ys : List α} {y : α}
    (h : firstImprovement cost bound ys = some y) : y ∈ ys ∧ cost y < bound := by
  induction ys with
  | nil => simp [firstImprovement] at h
  | cons z zs ih =>
    by_cases hz : cost z < bound
    · have heq : z = y := by simpa [firstImprovement, hz] using h
      subst y
      exact ⟨List.mem_cons_self, hz⟩
    · have h' := ih (by simpa [firstImprovement, hz] using h)
      exact ⟨List.mem_cons_of_mem z h'.1, h'.2⟩

theorem firstImprovement_none {cost : α → Nat} {bound : Nat} {ys : List α}
    (h : firstImprovement cost bound ys = none) : ∀ y ∈ ys, bound ≤ cost y := by
  induction ys with
  | nil => simp
  | cons z zs ih =>
    by_cases hz : cost z < bound
    · simp [firstImprovement, hz] at h
    · have h' := ih (by simpa [firstImprovement, hz] using h)
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Nat.le_of_not_gt hz
      · exact h' y hy

/-- Return the final state and the number of strict improvement steps taken. -/
def run (cost : α → Nat) (neighbors : α → List α) : Nat → α → α × Nat
  | 0, x => (x, 0)
  | fuel + 1, x =>
    match firstImprovement cost (cost x) (neighbors x) with
    | none => (x, 0)
    | some y =>
      let (final, steps) := run cost neighbors fuel y
      (final, steps + 1)

/-- Each successful step uses at least one unit of the initial cost. -/
theorem run_cost_add_steps_le (cost : α → Nat) (neighbors : α → List α)
    (fuel : Nat) (x : α) :
    cost (run cost neighbors fuel x).1 + (run cost neighbors fuel x).2 ≤ cost x := by
  induction fuel generalizing x with
  | zero => simp [run]
  | succ fuel ih =>
    cases h : firstImprovement cost (cost x) (neighbors x) with
    | none => simp [run, h]
    | some y =>
      have hlt := (firstImprovement_some h).2
      have hbudget := ih y
      rcases he : run cost neighbors fuel y with ⟨final, steps⟩
      rw [he] at hbudget
      simp [run, h, he]
      change cost final + steps ≤ cost y at hbudget
      omega

theorem run_cost_le (cost : α → Nat) (neighbors : α → List α) (fuel : Nat) (x : α) :
    cost (run cost neighbors fuel x).1 ≤ cost x := by
  have h := run_cost_add_steps_le cost neighbors fuel x
  omega

theorem run_steps_le (cost : α → Nat) (neighbors : α → List α) (fuel : Nat) (x : α) :
    (run cost neighbors fuel x).2 ≤ cost x := by
  have h := run_cost_add_steps_le cost neighbors fuel x
  omega

def IsLocalMin (cost : α → Nat) (neighbors : α → List α) (x : α) : Prop :=
  ∀ y ∈ neighbors x, cost x ≤ cost y

theorem run_local_min (cost : α → Nat) (neighbors : α → List α)
    (fuel : Nat) (x : α) (hfuel : cost x ≤ fuel) :
    IsLocalMin cost neighbors (run cost neighbors fuel x).1 := by
  induction fuel generalizing x with
  | zero =>
    have hx : cost x = 0 := Nat.eq_zero_of_le_zero hfuel
    intro y _
    change cost x ≤ cost y
    rw [hx]
    exact Nat.zero_le _
  | succ fuel ih =>
    cases h : firstImprovement cost (cost x) (neighbors x) with
    | none =>
      simpa [run, h, IsLocalMin] using firstImprovement_none h
    | some y =>
      have hlt := (firstImprovement_some h).2
      have hcost : cost y ≤ fuel := by omega
      have hlocal := ih y hcost
      rcases he : run cost neighbors fuel y with ⟨final, steps⟩
      rw [he] at hlocal
      simpa [run, h, he] using hlocal

end PTASDescent