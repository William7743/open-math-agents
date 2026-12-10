import Catalogue99Bridge
import RootScore

namespace Coverage99

open Catalogue99 SimpleGraph

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Each entry gives the augmented graph's adjacency rows and a certified vertex.
    Every entry has root `Catalogue99.root`, with label 27. -/
def rootedRows : List (Array Nat × Fin 28) :=
  [(case01Rows, 11),
   (case02Rows, 21),
   (case03Rows, 6),
   (case04Rows, 4),
   (case05Rows, 5),
   (case06Rows, 5),
   (case07Rows, 1),
   (case08Rows, 4),
   (case09Rows, 0),
   (case10Rows, 21),
   (case11Rows, 12),
   (case12Rows, 4),
   (case13Rows, 11),
   (case14Rows, 3),
   (case15Rows, 6),
   (case16Rows, 19),
   (case17Rows, 1),
   (case18Rows, 25),
   (case19Rows, 0),
   (case20Rows, 20),
   (case21Rows, 21),
   (case22Rows, 21),
   (case23Rows, 0),
   (case24Rows, 2),
   (case25Rows, 1),
   (case26Rows, 11),
   (case27Rows, 15),
   (case28Rows, 1),
   (case29Rows, 8),
   (case30Rows, 1),
   (case31Rows, 17),
   (case32Rows, 13),
   (case33Rows, 5),
   (case34Rows, 20),
   (case35Rows, 2),
   (case36Rows, 19),
   (case37Rows, 2),
   (case38Rows, 6),
   (case39Rows, 19),
   (case40Rows, 9),
   (case41Rows, 10),
   (case42Rows, 16),
   (case43Rows, 2),
   (case44Rows, 0),
   (case45Rows, 6),
   (case46Rows, 0),
   (case47Rows, 23),
   (case48Rows, 18),
   (case49Rows, 1),
   (case50Rows, 0),
   (case51Rows, 0),
   (case52Rows, 13),
   (case53Rows, 1),
   (case54Rows, 22),
   (case55Rows, 9),
   (case56Rows, 12),
   (case57Rows, 5),
   (case58Rows, 14),
   (case59Rows, 11),
   (case60Rows, 6),
   (case61Rows, 4),
   (case62Rows, 20),
   (case63Rows, 20),
   (case64Rows, 7),
   (case65Rows, 18),
   (case66Rows, 1),
   (case67Rows, 21),
   (case68Rows, 1),
   (case69Rows, 13),
   (case70Rows, 13),
   (case71Rows, 13),
   (case72Rows, 1),
   (case73Rows, 2),
   (case74Rows, 5),
   (case75Rows, 9),
   (case76Rows, 2),
   (case77Rows, 7),
   (case78Rows, 23),
   (case79Rows, 0),
   (case80Rows, 26),
   (case81Rows, 16),
   (case82Rows, 17),
   (case83Rows, 17),
   (case84Rows, 5),
   (case85Rows, 2),
   (case86Rows, 8),
   (case87Rows, 19),
   (case88Rows, 7),
   (case89Rows, 7),
   (case90Rows, 2),
   (case91Rows, 0),
   (case92Rows, 8),
   (case93Rows, 0),
   (case94Rows, 1),
   (case95Rows, 18),
   (case96Rows, 6),
   (case97Rows, 6),
   (case98Rows, 0),
   (case99Rows, 21)]

private def verifiedEntries : List (Array Nat × Fin 28) → Prop
  | [] => True
  | (rows, other) :: entries => Verified rows other ∧ verifiedEntries entries

private theorem verified_of_mem {entries : List (Array Nat × Fin 28)}
    (all : verifiedEntries entries) {rows : Array Nat} {other : Fin 28}
    (mem : (rows, other) ∈ entries) : Verified rows other := by
  induction entries with
  | nil => simp at mem
  | cons first entries ih =>
    obtain ⟨a, b⟩ := first
    change Verified a b ∧ verifiedEntries entries at all
    rcases List.mem_cons.mp mem with eq | tail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact all.1
    · exact ih all.2 tail

private theorem all_verified : verifiedEntries rootedRows :=
  ⟨case01,
    case02,
    case03,
    case04,
    case05,
    case06,
    case07,
    case08,
    case09,
    case10,
    case11,
    case12,
    case13,
    case14,
    case15,
    case16,
    case17,
    case18,
    case19,
    case20,
    case21,
    case22,
    case23,
    case24,
    case25,
    case26,
    case27,
    case28,
    case29,
    case30,
    case31,
    case32,
    case33,
    case34,
    case35,
    case36,
    case37,
    case38,
    case39,
    case40,
    case41,
    case42,
    case43,
    case44,
    case45,
    case46,
    case47,
    case48,
    case49,
    case50,
    case51,
    case52,
    case53,
    case54,
    case55,
    case56,
    case57,
    case58,
    case59,
    case60,
    case61,
    case62,
    case63,
    case64,
    case65,
    case66,
    case67,
    case68,
    case69,
    case70,
    case71,
    case72,
    case73,
    case74,
    case75,
    case76,
    case77,
    case78,
    case79,
    case80,
    case81,
    case82,
    case83,
    case84,
    case85,
    case86,
    case87,
    case88,
    case89,
    case90,
    case91,
    case92,
    case93,
    case94,
    case95,
    case96,
    case97,
    case98,
    case99,
    True.intro⟩

/-- The rooted graph `(J, v)` is represented by some entry in the explicit table. -/
def Covered {V : Type*} (J : SimpleGraph V) (v : V) : Prop :=
  ∃ rows other, (rows, other) ∈ rootedRows ∧
    ∃ e : J ≃g graph rows, e v = root

/-- A covered graph has a degree-seven vertex with score strictly below the root's. -/
theorem lower_score_of_covered {V : Type*} [Fintype V] [DecidableEq V]
    (J : SimpleGraph V) [DecidableRel J.Adj] (v : V) (covered : Covered J v) :
    J.degree v = 7 ∧ ∃ w, J.degree w = 7 ∧ RootScore.score J w < RootScore.score J v := by
  obtain ⟨rows, other, mem, e, hv⟩ := covered
  obtain ⟨rootDegree, otherDegree, scoreLt⟩ :=
    verified_score (verified_of_mem all_verified mem)
  have rootPreimage : e.symm root = v := by rw [← hv, e.symm_apply_apply]
  refine ⟨?_, e.symm other, ?_, ?_⟩
  · rw [← rootPreimage, ← RootScore.degree_iso e.symm root]
    exact rootDegree
  · rw [← RootScore.degree_iso e.symm other]
    exact otherDegree
  · rw [← rootPreimage, ← RootScore.score_iso e.symm root, ← RootScore.score_iso e.symm other]
    exact scoreLt

#print axioms lower_score_of_covered

end Coverage99
