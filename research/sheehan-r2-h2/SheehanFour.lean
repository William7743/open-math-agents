import SheehanSwitch

/-! A four-chord replacement supported on eight consecutive vertices. -/
namespace SheehanFour
open SimpleGraph

private def newPos (i : ℕ) : ℕ :=
  if i = 2 then 5 else if i = 3 then 6 else if i = 5 then 2 else if i = 6 then 3 else i

private def newOrder (m : ℕ) : Fin (m+8) ≃ Fin (m+8) where
  toFun i := ⟨newPos i.val, by unfold newPos; split_ifs <;> omega⟩
  invFun i := ⟨newPos i.val, by unfold newPos; split_ifs <;> omega⟩
  left_inv i := by apply Fin.ext; change newPos (newPos i.val) = i.val
                   unfold newPos; split_ifs <;> omega
  right_inv i := by apply Fin.ext; change newPos (newPos i.val) = i.val
                    unfold newPos; split_ifs <;> omega

/-- In any graph containing the consecutive rim 0,1,... and chords
1–5, 6–4, 4–2 and 3–7, the initial segment can be replaced by
0,1,5,6,4,2,3,7 without affecting the rest of the circuit. -/
theorem second_of_four_chords {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (c : G.Walk v v) (e : Fin (m+8) ≃ V)
    (rim : ∀ i : Fin (m+8), G.Adj (e i) (e (i+1)))
    (h₁ : G.Adj (e 1) (e 5)) (h₂ : G.Adj (e 6) (e 4))
    (h₃ : G.Adj (e 4) (e 2)) (h₄ : G.Adj (e 3) (e 7))
    (hnew : s(e 1,e 5) ∉ c.edges) :
    ∃ (w : V) (d : G.Walk w w), LovaszPlummerConjecture.IsHamiltonianCycle G d ∧
      d.edges.toFinset ≠ c.edges.toFinset := by
  classical
  let f := (newOrder m).trans e
  have hstep (i : Fin (m+8)) : G.Adj (f i) (f (i+1)) := by
    have hmod : (1 : Fin (m+8)).val = 1 := rfl
    by_cases hi : i.val ≤ 6
    · obtain ⟨i, hi'⟩ := i
      change i ≤ 6 at hi
      interval_cases i
      · exact rim 0
      · exact h₁
      · exact rim 5
      · exact h₂
      · exact h₃
      · exact rim 2
      · exact h₄
    · have hi₁ : newOrder m i = i := by
        apply Fin.ext; change newPos i.val = i.val
        unfold newPos; split_ifs <;> omega
      have hi₂ : newOrder m (i+1) = i+1 := by
        apply Fin.ext
        change newPos (i+1).val = (i+1).val
        rw [Fin.val_add, hmod]
        by_cases hlast : i.val+1 = m+8
        · rw [hlast, Nat.mod_self]; rfl
        · rw [Nat.mod_eq_of_lt (by omega)]
          unfold newPos; split_ifs <;> omega
      change G.Adj (e (newOrder m i)) (e (newOrder m (i+1)))
      rw [hi₁,hi₂]; exact rim i
  obtain ⟨F,hFG,hconn,hdeg,hcycle⟩ := SheehanSwitch.cyclic_factor (m := m+5) G f hstep
  have hedge : F.Adj (e 1) (e 5) := hcycle 1
  exact SheehanCertificate.second_cycle_of_connected_two_factor c hFG hconn hdeg
    (F.mem_edgeSet.mpr hedge) hnew
end SheehanFour

#print axioms SheehanFour.second_of_four_chords