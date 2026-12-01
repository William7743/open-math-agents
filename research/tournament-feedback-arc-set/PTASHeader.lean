import OMAStatements.S_opg_ptas_for_feedback_arc_set_in_tournaments

namespace PTASHeader
open Computability Turing StateTransition
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

abbrev Handler := TM2.Stmt (fun _ : Unit => Γ') (Option Bool) (Option Γ')

def tournamentWord (x : Input) : List Γ' :=
  encodeNatural x.1 ++ (List.ofFn fun v : Fin x.1 =>
    List.ofFn fun w : Fin x.1 => Γ'.bit (x.2 v w)).flatten

/-- Two scan labels, followed by a handler on the remaining tournament word. -/
def compiled (t : Handler) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ := fun _ => Γ'
  Λ := Option Bool
  main := some false
  σ := Option Γ'
  initialState := none
  m
    | none => t
    | some last => .pop () (fun _ a => a)
        (.branch (fun a => a == some Γ'.comma)
          (.load (fun _ => none) (.goto (fun _ => if last then none else some true)))
          (.load (fun _ => none) (.goto (fun _ => some last))))

def machine (t : Handler) : TM2ComputableAux Γ' Γ' :=
  ⟨compiled t, Equiv.refl _, Equiv.refl _⟩

private def cfg (t : Handler) (label : Option Bool) (xs : List Γ') : (compiled t).Cfg :=
  ⟨some label, none, fun _ => xs⟩

private theorem bit_step (t : Handler) (last b : Bool) (xs : List Γ') :
    (compiled t).step (cfg t (some last) (.bit b :: xs)) = some (cfg t (some last) xs) := by
  cases last <;> cases b <;> rfl

private theorem comma_step (t : Handler) (last : Bool) (xs : List Γ') :
    (compiled t).step (cfg t (some last) (.comma :: xs)) =
      some (cfg t (if last then none else some true) xs) := by cases last <;> rfl

private theorem consume (t : Handler) (last : Bool) (bits : List Bool) (xs : List Γ') :
    (Option.bind · (compiled t).step)^[bits.length + 1]
      (some (cfg t (some last) (bits.map Γ'.bit ++ .comma :: xs))) =
      some (cfg t (if last then none else some true) xs) := by
  induction bits with
  | nil => exact comma_step t last xs
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    change (Option.bind · (compiled t).step)^[bs.length + 1]
      ((compiled t).step (cfg t (some last) (.bit b :: _))) = _
    rw [bit_step]
    exact ih

private theorem dispatch (t : Handler) (key value : List Γ')
    (h : TM2.stepAux t none (fun _ => key) = ⟨none, none, fun _ => value⟩) :
    (compiled t).step (cfg t none key) = some (haltList (compiled t) value) :=
  congrArg some h

theorem eval_handler (t : Handler) (ε : Tolerance) (x : Input) (value : List Γ')
    (hit : TM2.stepAux t none (fun _ => tournamentWord x) = ⟨none, none, fun _ => value⟩) :
    Nonempty (TM2OutputsInTime (machine t).tm ((encodeInput ε x).map (machine t).inputAlphabet.symm)
      (some (value.map (machine t).outputAlphabet.symm)) (encodeInput ε x).length) := by
  let a := encodeNat ε.val.num.natAbs
  let b := encodeNat ε.val.den
  have hw : encodeInput ε x = a.map Γ'.bit ++ Γ'.comma :: (b.map Γ'.bit ++ Γ'.comma :: tournamentWord x) := by
    simp [a, b, encodeInput, tournamentWord, encodeNatural, List.append_assoc]
  change Nonempty (TM2OutputsInTime (compiled t) ((encodeInput ε x).map id) (some (value.map id)) _)
  erw [List.map_id (encodeInput ε x), List.map_id value]
  rw [hw]
  refine ⟨⟨⟨1 + ((b.length + 1) + (a.length + 1)), ?_⟩, ?_⟩⟩
  · change (Option.bind · (compiled t).step)^[1 + ((b.length + 1) + (a.length + 1))]
      (some (cfg t (some false) _)) = some (haltList (compiled t) value)
    rw [Function.iterate_add_apply, Function.iterate_add_apply]
    erw [consume t false a (b.map Γ'.bit ++ Γ'.comma :: tournamentWord x)]
    change (Option.bind · (compiled t).step)^[1]
      ((Option.bind · (compiled t).step)^[b.length + 1] (some (cfg t (some true) _))) = _
    erw [consume t true b (tournamentWord x)]
    exact dispatch t _ _ hit
  · change 1 + ((b.length + 1) + (a.length + 1)) ≤ _
    simp only [List.length_append, List.length_cons, List.length_map]
    have : 0 < (tournamentWord x).length := by simp [tournamentWord, encodeNatural]
    omega


/-- Without further processing, the scanner returns the unchanged tournament suffix. -/
theorem strips_accuracy (ε : Tolerance) (x : Input) :
    Nonempty (TM2OutputsInTime (machine .halt).tm
      ((encodeInput ε x).map (machine .halt).inputAlphabet.symm)
      (some ((tournamentWord x).map (machine .halt).outputAlphabet.symm))
      (encodeInput ε x).length) :=
  eval_handler .halt ε x _ rfl

end PTASHeader
#print axioms PTASHeader.strips_accuracy
