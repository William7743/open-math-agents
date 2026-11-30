import SheehanFour

/-! Two Hamiltonian cycles for an even polygon with parity-dependent chords. -/
namespace SheehanFamily
open SimpleGraph

/-- Add edges of step two at even labels and step four at odd labels. -/
def chords (k : ℕ) : SimpleGraph (Fin (2*k+10)) :=
  SimpleGraph.fromRel fun x y => y = if x.val % 2 = 0 then x+2 else x+4

def graph (k : ℕ) : SimpleGraph (Fin (2*k+10)) := cycleGraph _ ⊔ chords k

theorem two_cycles (k : ℕ) :
    ∃ (c : (graph k).Walk 0 0) (w : Fin (2*k+10)) (d : (graph k).Walk w w),
      LovaszPlummerConjecture.IsHamiltonianCycle (graph k) c ∧
      LovaszPlummerConjecture.IsHamiltonianCycle (graph k) d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  let C := cycleGraph (2*k+10)
  have hsub : C ≤ graph k := le_sup_left
  obtain ⟨c,hc,hedges⟩ := SheehanCertificate.hamiltonian_of_connected_two_regular C
    cycleGraph_connected (fun _ => cycleGraph_degree_three_le) 0
  let r := c.mapLe hsub
  have hr : LovaszPlummerConjecture.IsHamiltonianCycle (graph k) r := by
    refine ⟨(Walk.isCycle_mapLe hsub).mpr hc.1, ?_⟩
    intro u
    simpa only [r, Walk.support_mapLe_eq_support] using hc.2 u
  have hn : s((1 : Fin (2*k+10)),5) ∉ r.edges := by
    rw [show r.edges = c.edges from Walk.edges_mapLe_eq_edges hsub c, hedges]
    change ¬ (cycleGraph (2*k+10)).Adj 1 5
    rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add']
    simp (disch := omega) [Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt]
  have step (i : Fin (2*k+10)) : (graph k).Adj i (i+1) :=
    hsub (cycleGraph_adj.mpr (Or.inr (by simp)))
  have b₁ : (chords k).Adj 1 5 := by
    simp (disch := omega) [chords, Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt]
  have b₂ : (chords k).Adj 6 4 := by
    simp (disch := omega) [chords, Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt]
  have b₃ : (chords k).Adj 4 2 := by
    simp (disch := omega) [chords, Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt]
  have b₄ : (chords k).Adj 3 7 := by
    simp (disch := omega) [chords, Fin.ext_iff, Fin.val_add, Nat.mod_eq_of_lt]
  obtain ⟨w,d,hd,hne⟩ := SheehanFour.second_of_four_chords (m := 2*k+2) r (Equiv.refl _) step
    (Or.inr b₁) (Or.inr b₂) (Or.inr b₃) (Or.inr b₄) hn
  exact ⟨r,w,d,hr,hd,hne⟩
end SheehanFamily

#print axioms SheehanFamily.two_cycles