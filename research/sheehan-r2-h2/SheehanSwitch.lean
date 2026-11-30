import SheehanFactor
import Mathlib

/-! Swapping two consecutive blocks of a cyclic vertex ordering. -/

namespace SheehanSwitch
open SimpleGraph

/-- Index in the old order when blocks of lengths a and b-a change places. -/
private def blockPos (a b i : ℕ) : ℕ :=
  if i < b-a then a+i else if i < b then i-(b-a) else i

private def blockPerm {n : ℕ} (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) : Fin n ≃ Fin n where
  toFun i := ⟨blockPos a b i.val, by unfold blockPos; split_ifs <;> omega⟩
  invFun i := ⟨blockPos (b-a) b i.val, by unfold blockPos; split_ifs <;> omega⟩
  left_inv i := by apply Fin.ext; change blockPos (b-a) b (blockPos a b i.val) = i.val
                   unfold blockPos; split_ifs <;> omega
  right_inv i := by apply Fin.ext; change blockPos a b (blockPos (b-a) b i.val) = i.val
                    unfold blockPos; split_ifs <;> omega

private def nextPos (n i : ℕ) : ℕ := if i+1 < n then i+1 else 0

/-- Every consecutive pair in the new cyclic order is an old consecutive pair
or one of the three specified new boundary pairs. -/
private theorem block_step {n a b i : ℕ} (ha : 0 < a) (hab : a < b) (hb : b < n)
    (hi : i < n) :
    let x := blockPos a b i
    let y := blockPos a b (nextPos n i)
    y = nextPos n x ∨ (x = b-1 ∧ y = 0) ∨
      (x = a-1 ∧ y = b) ∨ (x = n-1 ∧ y = a) := by
  dsimp only
  unfold blockPos nextPos
  split_ifs <;> omega

private theorem val_succ {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) :
    (i+1).val = nextPos n i.val := by
  have h1 : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1]
  unfold nextPos
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hlast : i.val+1 = n := by omega
    rw [hlast,Nat.mod_self]

/-- A cyclic permutation of the three boundary connections gives another cyclic
ordering. The edge from old position b-1 to 0 belongs to the new ordering. -/
theorem three_cut_order {n : ℕ} [NeZero n] {V : Type*} (G : SimpleGraph V)
    (e : Fin n ≃ V) (a b : ℕ) (ha : 0 < a) (hab : a < b) (hb : b < n)
    (rim : ∀ i : Fin n, G.Adj (e i) (e (i+1)))
    (h₁ : G.Adj (e ⟨b-1, by omega⟩) (e 0))
    (h₂ : G.Adj (e ⟨a-1, by omega⟩) (e ⟨b,hb⟩))
    (h₃ : G.Adj (e ⟨n-1, by omega⟩) (e ⟨a,by omega⟩)) :
    ∃ f : Fin n ≃ V, (∀ i : Fin n, G.Adj (f i) (f (i+1))) ∧
      ∃ j : Fin n, f j = e ⟨b-1, by omega⟩ ∧ f (j+1) = e 0 := by
  let p := blockPerm (n := n) a b hab.le hb.le
  have hn : 2 ≤ n := by omega
  refine ⟨p.trans e, ?_, ?_⟩
  · intro i
    change G.Adj (e (p i)) (e (p (i+1)))
    have hj := block_step ha hab hb i.isLt
    rw [← val_succ hn i] at hj
    change ((p (i+1)).val = nextPos n (p i).val ∨ _) at hj
    rcases hj with h | ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
    · have heq : p (i+1) = p i+1 := Fin.ext (h.trans (val_succ hn (p i)).symm)
      rw [heq]; exact rim _
    · exact (show p i = ⟨b-1,by omega⟩ from Fin.ext hx) ▸
        (show p (i+1) = 0 from Fin.ext hy) ▸ h₁
    · exact (show p i = ⟨a-1,by omega⟩ from Fin.ext hx) ▸
        (show p (i+1) = ⟨b,hb⟩ from Fin.ext hy) ▸ h₂
    · exact (show p i = ⟨n-1,by omega⟩ from Fin.ext hx) ▸
        (show p (i+1) = ⟨a,by omega⟩ from Fin.ext hy) ▸ h₃
  · let j : Fin n := ⟨b-a-1, by omega⟩
    refine ⟨j, congrArg e (Fin.ext ?_), congrArg e (Fin.ext ?_)⟩
    · change blockPos a b (b-a-1) = b-1
      unfold blockPos; split_ifs <;> omega
    · change blockPos a b (j+1).val = 0
      rw [val_succ hn]
      change blockPos a b (nextPos n (b-a-1)) = 0
      unfold blockPos nextPos; split_ifs <;> omega
open scoped Classical in
theorem cyclic_factor {m : ℕ} {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : Fin (m+3) ≃ V) (h : ∀ i : Fin (m+3), G.Adj (f i) (f (i+1))) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.Connected ∧ (∀ v, F.degree v = 2) ∧
      ∀ i : Fin (m+3), F.Adj (f i) (f (i+1)) := by
  classical
  let C := cycleGraph (m+3)
  let F := C.comap f.symm
  let iso := Iso.comap f.symm C
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    change C.Adj (f.symm x) (f.symm y) at hxy
    rcases cycleGraph_adj.mp hxy with hxy | hxy
    · have he := sub_eq_iff_eq_add'.mp hxy
      simpa [← he] using (h (f.symm y)).symm
    · have he := sub_eq_iff_eq_add'.mp hxy
      simpa [← he] using h (f.symm x)
  · exact iso.symm.connected_iff.mp cycleGraph_connected
  · intro v
    convert (iso.degree_eq v).symm.trans cycleGraph_degree_three_le using 1
    congr 1
    apply Subsingleton.elim
  · intro i
    change (cycleGraph (m+3)).Adj (f.symm (f i)) (f.symm (f (i+1)))
    simp [cycleGraph_adj]

/-- Reconnect three cuts in cyclic order. One off-rim boundary edge suffices
to distinguish the constructed Hamiltonian cycle from the reference walk. -/
theorem second_of_three_cuts {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (c : G.Walk v v) (e : Fin (m+3) ≃ V)
    (a b : ℕ) (ha : 0 < a) (hab : a < b) (hb : b < m+3)
    (rim : ∀ i : Fin (m+3), G.Adj (e i) (e (i+1)))
    (h₁ : G.Adj (e ⟨b-1, by omega⟩) (e 0))
    (h₂ : G.Adj (e ⟨a-1, by omega⟩) (e ⟨b,hb⟩))
    (h₃ : G.Adj (e ⟨m+3-1, by omega⟩) (e ⟨a,by omega⟩))
    (hnew : s(e ⟨b-1, by omega⟩, e 0) ∉ c.edges) :
    ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  classical
  obtain ⟨f, hf, j, hj, hj'⟩ := three_cut_order G e a b ha hab hb rim h₁ h₂ h₃
  obtain ⟨F, hFG, hc, hdeg, hstep⟩ := cyclic_factor G f hf
  have hedge := hstep j
  rw [hj,hj'] at hedge
  exact SheehanCertificate.second_cycle_of_connected_two_factor c hFG hc hdeg
    (F.mem_edgeSet.mpr hedge) hnew

end SheehanSwitch

#print axioms SheehanSwitch.second_of_three_cuts