import MRHost

/-! # The host graph remains connected after deleting a vertex -/

namespace MRHost

theorem no_split {n : ℕ} (G : SimpleGraph (Fin n)) :
    ¬ ∃ (hub : Fin n × Fin 5) (part : Fin n × Fin 5 → Bool),
      (∀ ⦃v w⦄, (graph G).Adj v w → v ≠ hub → w ≠ hub → part v = part w) ∧
      (∃ v, v ≠ hub ∧ part v = false) ∧ (∃ v, v ≠ hub ∧ part v = true) := by
  classical
  rintro ⟨hub, part, same, ⟨v, hv, hfalse⟩, ⟨w, hw, htrue⟩⟩
  obtain ⟨rail, hrail, hrailHub⟩ :
      ∃ a : Fin 5, (a = 3 ∨ a = 4) ∧ a ≠ hub.2 := by
    by_cases h : (3 : Fin 5) = hub.2
    · exact ⟨4, Or.inr rfl, fun he => (by decide : (4 : Fin 5) ≠ 3) (he.trans h.symm)⟩
    · exact ⟨3, Or.inl rfl, h⟩
  have rail_ne_zero : rail ≠ 0 := by
    rcases hrail with h | h <;> rw [h] <;> decide
  have rail_off_hub (i : Fin n) : (i, rail) ≠ hub :=
    fun h => hrailHub (congrArg Prod.snd h)
  have hn : 0 < n := Nat.zero_lt_of_lt hub.1.isLt
  -- Consecutive vertices of the surviving rail have the same value of `part`.
  have rail_const (k : ℕ) (hk : k < n) :
      part (⟨k, hk⟩, rail) = part (⟨0, hn⟩, rail) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have edge : (graph G).Adj (⟨k + 1, hk⟩, rail) (⟨k, hk'⟩, rail) :=
        adj_iff.mpr (Or.inr (Or.inr ⟨rfl, hrail, Or.inr rfl⟩))
      exact (same edge (rail_off_hub _) (rail_off_hub _)).trans (ih hk')
  -- Within each fiber, the four nonzero tags form a clique.
  have backup_const (i : Fin n) (b : Fin 5) (hb : b ≠ 0) (hoff : (i, b) ≠ hub) :
      part (i, b) = part (⟨0, hn⟩, rail) := by
    by_cases he : b = rail
    · subst b
      exact rail_const i.val i.isLt
    · have edge : (graph G).Adj (i, b) (i, rail) :=
        adj_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨hb, rail_ne_zero, he⟩⟩))
      exact (same edge hoff (rail_off_hub i)).trans (rail_const i.val i.isLt)
  have original_const (i : Fin n) (hoff : (i, (0 : Fin 5)) ≠ hub)
      (h1 : (i, (1 : Fin 5)) ≠ hub) :
      part (i, 0) = part (⟨0, hn⟩, rail) := by
    have edge : (graph G).Adj (i, 0) (i, 1) :=
      adj_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩))
    exact (same edge hoff h1).trans (backup_const i 1 (by decide) h1)
  have part_const (x : Fin n × Fin 5) (hx : x ≠ hub) :
      part x = part (⟨0, hn⟩, rail) := by
    rcases x with ⟨i, b⟩
    by_cases hb : b = 0
    · subst b
      by_cases h1 : (i, (1 : Fin 5)) = hub
      · by_cases hi : isolated G i
        · have h2 : (i, (2 : Fin 5)) ≠ hub := by
            rw [← h1]
            exact fun h => (by decide : (2 : Fin 5) ≠ 1) (congrArg Prod.snd h)
          have edge : (graph G).Adj (i, 0) (i, 2) :=
            adj_iff.mpr (Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, hi⟩⟩)⟩))
          exact (same edge hx h2).trans (backup_const i 2 (by decide) h2)
        · obtain ⟨j, hj⟩ : ∃ j, G.Adj i j := by
            unfold isolated at hi
            push Not at hi
            exact hi
          have hj0 : (j, (0 : Fin 5)) ≠ hub := by
            rw [← h1]
            exact fun h => (by decide : (0 : Fin 5) ≠ 1) (congrArg Prod.snd h)
          have hj1 : (j, (1 : Fin 5)) ≠ hub := by
            rw [← h1]
            intro h
            have hji : j = i := congrArg Prod.fst h
            subst j
            exact G.loopless.irrefl i hj
          have edge : (graph G).Adj (i, 0) (j, 0) := adj_iff.mpr (Or.inl ⟨rfl, rfl, hj⟩)
          exact (same edge hx hj0).trans (original_const j hj0 hj1)
      · exact original_const i hx h1
    · exact backup_const i b hb hx
  have hvw : part v = part w := (part_const v hv).trans (part_const w hw).symm
  rw [hfalse, htrue] at hvw
  contradiction

end MRHost

#print axioms MRHost.no_split
