import IamondBase

namespace OMA.S_oeis_a392363

/-- Swapping the first two lifted coordinates negates the cell's column. -/
def orient01 : G ≃g G where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv := by rintro ⟨r, c⟩; simp
  right_inv := by rintro ⟨r, c⟩; simp
  map_rel_iff' := by
    rintro ⟨r, c⟩ ⟨s, t⟩
    change G.Adj (r, -c) (s, -t) ↔ G.Adj (r, c) (s, t)
    simp only [G, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, even_iff_two_dvd]
    omega

/-- Swap the first and third lifted coordinates and project back to cells. -/
private def swap02 (p : ℤ × ℤ) : ℤ × ℤ :=
  let parity := (p.1 + p.2) % 2
  ((parity - p.1 + p.2) / 2, p.1 - (parity - p.1 - p.2) / 2)

private theorem swap02_involutive : Function.Involutive swap02 := by
  rintro ⟨r, c⟩
  simp only [swap02, Prod.mk.injEq]
  constructor <;> omega

private theorem swap02_adj {p q : ℤ × ℤ} (h : G.Adj p q) :
    G.Adj (swap02 p) (swap02 q) := by
  rcases p with ⟨r, c⟩
  rcases q with ⟨s, t⟩
  simp only [swap02, G, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, even_iff_two_dvd] at *
  rcases h with ⟨hne, (hh | hv) | (hh | hv)⟩ <;> omega

def orient02 : G ≃g G where
  toFun := swap02
  invFun := swap02
  left_inv := swap02_involutive
  right_inv := swap02_involutive
  map_rel_iff' := by
    intro p q
    change G.Adj (swap02 p) (swap02 q) ↔ G.Adj p q
    constructor
    · intro h
      have hh := swap02_adj h
      rw [swap02_involutive p, swap02_involutive q] at hh
      exact hh
    · exact swap02_adj

theorem orient01_origin : orient01 (0, 0) = (0, 0) := by decide

theorem orient02_origin : orient02 (0, 0) = (0, 0) := by decide

/-- The neighbours incident to the origin, ordered by lifted coordinate. -/
def originEdges (f : G ≃g G) : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) :=
  (f (0, 1), f (0, -1), f (1, 0))

theorem origin_neighbours (p : ℤ × ℤ) :
    G.Adj (0, 0) p ↔ p = (0, 1) ∨ p = (0, -1) ∨ p = (1, 0) := by
  rcases p with ⟨r, c⟩
  simp only [G, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq, even_iff_two_dvd]
  omega

theorem orient01_edges : originEdges orient01 = ((0, -1), (0, 1), (1, 0)) := by decide

theorem orient02_edges : originEdges orient02 = ((1, 0), (0, -1), (0, 1)) := by decide

/-- Products of the two swaps that realize the six rooted orientations. -/
def rootedOrientations : List (G ≃g G) :=
  [.refl, orient01, orient02, orient01.comp orient02,
    orient02.comp orient01, orient01.comp (orient02.comp orient01)]

theorem rooted_orientations_fix_origin (f : G ≃g G) (hf : f ∈ rootedOrientations) :
    f (0, 0) = (0, 0) := by
  simp only [rootedOrientations, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem rooted_orientations : (rootedOrientations.map originEdges).Nodup := by decide

#print axioms orient01
#print axioms orient02
#print axioms origin_neighbours
#print axioms rooted_orientations_fix_origin
#print axioms rooted_orientations

end OMA.S_oeis_a392363
