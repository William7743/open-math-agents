import PTASHeader

namespace PTASFinite

open Computability PTASHeader
open OMA.S_opg_ptas_for_feedback_arc_set_in_tournaments

private def matrixWord {n : ℕ} (adj : Fin n → Fin n → Bool) : List Γ' :=
  (List.ofFn fun v : Fin n => List.ofFn fun w : Fin n => Γ'.bit (adj v w)).flatten

private theorem matrixWord_eq_ofFn {n : ℕ} (adj : Fin n → Fin n → Bool) :
    matrixWord adj = List.ofFn (fun i : Fin (n * n) =>
      Γ'.bit (adj (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)) := by
  rw [List.ofFn_mul (m := n) (n := n)]
  unfold matrixWord
  congr 1
  apply congrArg List.ofFn
  funext u
  apply congrArg List.ofFn
  funext v
  have h : finProdFinEquiv.symm (finProdFinEquiv (u, v)) = (u, v) :=
    finProdFinEquiv.symm_apply_apply _
  have hi : finProdFinEquiv (u, v) = ⟨(u : ℕ) * n + v, by
    have hbound := (finProdFinEquiv (u, v)).isLt
    change (v : ℕ) + n * (u : ℕ) < n * n at hbound
    simpa only [Nat.mul_comm n (u : ℕ), Nat.add_comm (v : ℕ)] using hbound⟩ := by
    apply Fin.ext
    change (v : ℕ) + n * (u : ℕ) = (u : ℕ) * n + v
    ac_rfl
  rw [hi] at h
  exact congrArg (fun e : Fin n × Fin n => Γ'.bit (adj e.1 e.2)) h.symm

private def readOrder (word : List Γ') : ℕ :=
  decodeNat ((word.takeWhile fun a => decide (a ≠ Γ'.comma)).map sectionΓ'Bool)

private theorem readOrder_tournamentWord (x : Input) : readOrder (tournamentWord x) = x.1 := by
  unfold readOrder tournamentWord encodeNatural
  rw [List.append_assoc, List.takeWhile_append_of_pos]
  · simp
    change decodeNat ((encodeNat x.1).map id) = x.1
    rw [List.map_id, decode_encodeNat]
  · intro a ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
    simp

/-- The count field and row-major matrix determine the input. -/
theorem tournamentWord_injective : Function.Injective tournamentWord := by
  intro ⟨n, adj⟩ ⟨m, other⟩ h
  have hnm := congrArg readOrder h
  simp only [readOrder_tournamentWord] at hnm
  cases hnm
  apply congrArg (Sigma.mk n)
  change encodeNatural n ++ matrixWord adj = encodeNatural n ++ matrixWord other at h
  have hm := List.append_cancel_left h
  rw [matrixWord_eq_ofFn, matrixWord_eq_ofFn] at hm
  funext u v
  have hv := congrFun (List.ofFn_injective hm) (finProdFinEquiv (u, v))
  simpa using hv

/-- Uniform bound for the word length on inputs whose vertex counts are at most `N`. -/
def wordBound (N : ℕ) : ℕ :=
  (∑ n ∈ Finset.range (N + 1), (encodeNatural n).length) + N * N

theorem tournamentWord_length_le {N : ℕ} (x : Input) (h : x.1 ≤ N) :
    (tournamentWord x).length ≤ wordBound N := by
  change (encodeNatural x.1 ++ matrixWord x.2).length ≤ _
  rw [List.length_append, matrixWord_eq_ofFn, List.length_ofFn]
  exact Nat.add_le_add
    (Finset.single_le_sum (f := fun n => (encodeNatural n).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega)))
    (Nat.mul_le_mul h h)

private theorem exists_optimal (x : Input) :
    ∃ π : Equiv.Perm (Fin x.1), ∀ σ : Equiv.Perm (Fin x.1), cost x.2 π ≤ cost x.2 σ := by
  obtain ⟨π, _, hπ⟩ := Finset.exists_min_image Finset.univ (cost x.2)
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  exact ⟨π, fun σ => hπ σ (Finset.mem_univ _)⟩

private noncomputable def boundedInputs (N : ℕ) : List Input :=
  (List.ofFn fun k : Fin (N + 1) =>
    (Finset.univ : Finset (Fin k.val → Fin k.val → Bool)).toList.map (Sigma.mk k.val)).flatten

private theorem mem_boundedInputs {N : ℕ} (x : Input) (hx : x.1 ≤ N) :
    x ∈ boundedInputs N := by
  let k : Fin (N + 1) := ⟨x.1, by omega⟩
  apply List.mem_flatten.mpr
  refine ⟨_, List.mem_ofFn.mpr ⟨k, rfl⟩, ?_⟩
  exact List.mem_map.mpr ⟨x.2, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

/-- A finite lookup table gives optimal rankings on every input of size at most `N`. -/
theorem exists_optimal_table (N : ℕ) :
    ∃ (table : List (List Γ' × List Γ')) (answer : Input → List ℕ),
      ∀ x, x.1 ≤ N →
        table.lookup (tournamentWord x) = some ((answer x).flatMap encodeNatural) ∧
        ∃ π : Equiv.Perm (Fin x.1),
          answer x = List.ofFn (fun v : Fin x.1 => (π v).val) ∧
            ∀ σ : Equiv.Perm (Fin x.1), cost x.2 π ≤ cost x.2 σ := by
  classical
  let answer (x : Input) := List.ofFn fun v : Fin x.1 => ((exists_optimal x).choose v).val
  let decode := Function.invFun tournamentWord
  have hdecode : Function.LeftInverse decode tournamentWord :=
    Function.leftInverse_invFun tournamentWord_injective
  let value (w : List Γ') := (answer (decode w)).flatMap encodeNatural
  refine ⟨((boundedInputs N).map tournamentWord).map (fun w => (w, value w)), answer, ?_⟩
  intro x hx
  constructor
  · rw [List.lookup_graph _ (List.mem_map_of_mem (mem_boundedInputs x hx))]
    simp [value, hdecode x]
  · exact ⟨(exists_optimal x).choose, rfl, (exists_optimal x).choose_spec⟩

end PTASFinite

