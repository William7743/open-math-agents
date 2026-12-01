import Mathlib.Computability.TuringMachine.Computable

namespace PTASTable

open Turing

variable {Γ Λ : Type}

abbrev Stmt (Γ Λ : Type) := TM2.Stmt (fun _ : Unit => Γ) Λ (Option Γ)

private theorem update_unit (s : Unit → List Γ) (word : List Γ) :
    Function.update s () word = fun _ => word := by
  funext k
  cases k
  exact Function.update_self () word s

/-- Push a word onto the single stack, restoring its left-to-right reading order. -/
private def pushWord (word : List Γ) (next : Stmt Γ Λ) : Stmt Γ Λ :=
  match word with
  | [] => next
  | x :: xs => pushWord xs (.push () (fun _ => x) next)

private theorem stepAux_pushWord (word : List Γ) (next : Stmt Γ Λ)
    (v : Option Γ) (input : List Γ) :
    TM2.stepAux (pushWord word next) v (fun _ => input) =
      TM2.stepAux next v (fun _ => word ++ input) := by
  induction word generalizing next with
  | nil => rfl
  | cons x xs ih => simp [pushWord, ih, update_unit]

/-- Test an exact key. If it fails, restore the input before trying the next row. -/
private def matchKey [BEq Γ] (pattern : List Γ) (yes no : Stmt Γ Λ) :
    Stmt Γ Λ :=
  match pattern with
  | [] =>
    .peek () (fun _ a => a)
      (.branch Option.isNone yes (.load (fun _ => none) no))
  | x :: xs =>
    .peek () (fun _ a => a)
      (.branch (fun a => a == some x)
        (.pop () (fun _ _ => none) (matchKey xs yes (.push () (fun _ => x) no)))
        (.load (fun _ => none) no))

private theorem stepAux_matchKey [BEq Γ] [LawfulBEq Γ] (pattern : List Γ)
    (yes no : Stmt Γ Λ) (v : Option Γ) (input : List Γ) :
    TM2.stepAux (matchKey pattern yes no) v (fun _ => input) =
      if input == pattern then TM2.stepAux yes none (fun _ => [])
      else TM2.stepAux no none (fun _ => input) := by
  induction pattern generalizing no v input with
  | nil =>
    cases input <;> simp [matchKey]
  | cons x xs ih =>
    cases input with
    | nil => simp [matchKey]
    | cons y ys =>
      by_cases h : y = x
      · subst y
        have hxx : (x == x) = true := beq_iff_eq.mpr rfl
        have hcons : ((x :: ys) == (x :: xs)) = (ys == xs) := by
          simp only [List.cons_beq_cons, hxx, Bool.true_and]
        rw [hcons]
        simp [matchKey, ih, update_unit]
      · simp [matchKey, show (y == x) = false from beq_eq_false_iff_ne.mpr h,
          List.cons_beq_cons]

/-- Compile a left-biased finite lookup table into one TM2 statement.
On a miss, the machine halts with the original stack. -/
def stmt [BEq Γ] : List (List Γ × List Γ) → Stmt Γ Λ
  | [] => .load (fun _ => none) .halt
  | (key, value) :: rows => matchKey key (pushWord value .halt) (stmt rows)

/-- A table hit consumes the key and leaves the value in the halted configuration. -/
theorem stepAux_eq_of_lookup [BEq Γ] [LawfulBEq Γ]
    {table : List (List Γ × List Γ)} {key value : List Γ} (v : Option Γ)
    (h : table.lookup key = some value) :
    TM2.stepAux (stmt (Λ := Λ) table) v (fun _ => key) =
      ⟨none, none, fun _ => value⟩ := by
  induction table generalizing v with
  | nil => simp at h
  | cons row rows ih =>
    rcases row with ⟨pattern, result⟩
    cases hb : (key == pattern) with
    | false =>
      simp [List.lookup_cons, hb] at h
      simpa [stmt, stepAux_matchKey, hb] using ih none h
    | true =>
      simp [List.lookup_cons, hb] at h
      subst value
      simp [stmt, stepAux_matchKey, hb, stepAux_pushWord]

/-- Unit-label machine with the same single input and output stack. -/
def machine [BEq Γ] [Fintype Γ] (table : List (List Γ × List Γ)) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Γ
  Λ := Unit
  main := ()
  σ := Option Γ
  initialState := none
  m := fun _ => stmt table

theorem step_eq_of_lookup [BEq Γ] [LawfulBEq Γ] [Fintype Γ]
    {table : List (List Γ × List Γ)} {key value : List Γ}
    (h : table.lookup key = some value) :
    (machine table).step (initList (machine table) key) =
      some (haltList (machine table) value) := by
  have hi : initList (machine table) key =
      (⟨some (), none, fun _ => key⟩ : (machine table).Cfg) := by
    congr
  have ho : haltList (machine table) value =
      (⟨none, none, fun _ => value⟩ : (machine table).Cfg) := by
    congr
  rw [hi, ho]
  change some (TM2.stepAux (stmt (Λ := Unit) table) none (fun _ => key)) = _
  rw [stepAux_eq_of_lookup none h]
  rfl

end PTASTable