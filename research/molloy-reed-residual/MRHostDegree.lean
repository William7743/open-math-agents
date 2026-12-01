import MRHost

/-! # Maximum degree of the host graph -/

namespace MRHost

private noncomputable def railSet {n : ℕ} (i : Fin n) (a : Fin 5) :
    Finset (Fin n × Fin 5) := by
  classical
  exact Finset.univ.filter (fun y : Fin n × Fin 5 => y.2 = a ∧ consecutive i y.1)

private theorem railCard {n : ℕ} (i : Fin n) (a : Fin 5) :
    (railSet i a).card ≤ 2 := by
  classical
  have h : (railSet i a).card ≤ ({i.val - 1, i.val + 1} : Finset ℕ).card := by
    apply Finset.card_le_card_of_injOn (fun y : Fin n × Fin 5 => y.1.val)
    · intro y hy
      unfold railSet at hy
      have hy' := (Finset.mem_filter.mp hy).2.2
      unfold consecutive at hy'
      rcases hy' with hsucc | hpred
      · simp [← hsucc]
      · have : y.1.val = i.val - 1 := by omega
        simp [this]
    · intro y hy z hz hyz
      unfold railSet at hy hz
      have hy' := (Finset.mem_filter.mp hy).2.1
      have hz' := (Finset.mem_filter.mp hz).2.1
      exact Prod.ext (Fin.ext hyz) (hy'.trans hz'.symm)
  refine h.trans ((Finset.card_insert_le _ _).trans ?_)
  simp

private theorem localCard {n : ℕ} (i : Fin n) (a : Fin 5) :
    ((Finset.univ.erase a).image (fun b : Fin 5 => (i, b))).card ≤ 4 := by
  apply Finset.card_image_le.trans
  simp [Finset.card_erase_of_mem (Finset.mem_univ a)]

private theorem railLocalCard {n : ℕ} (i : Fin n) (a : Fin 5) (ha : a ≠ 0) :
    (((Finset.univ.erase (0 : Fin 5)).erase a).image
      (fun b : Fin 5 => (i, b))).card ≤ 3 := by
  apply Finset.card_image_le.trans
  have hmem : a ∈ (Finset.univ : Finset (Fin 5)).erase 0 := by simp [ha]
  rw [Finset.card_erase_of_mem hmem,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 5))]
  decide

private theorem degree_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Fin n × Fin 5) : (graph G).degree x ≤ max (G.maxDegree + 1) 5 := by
  classical
  obtain ⟨i, a⟩ := x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases ha : a = 0
  · subst a
    by_cases hi : isolated G i
    · have hsub : (graph G).neighborFinset (i, 0) ⊆ ({(i, 1), (i, 2)} :
          Finset (Fin n × Fin 5)) := by
        intro y hy
        rcases (adj_iff.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)) with h | h | h
        · exact (hi _ h.2.2).elim
        · obtain ⟨heq, h⟩ := h
          have : y.2 = 1 ∨ y.2 = 2 := by simpa [link, hi] using h
          rcases this with h | h <;> simp [Prod.ext_iff, heq.symm, h]
        · exact (by simpa using h.2.1 : False).elim
      exact (Finset.card_le_card hsub).trans (by
        apply le_trans _ (le_max_right _ _)
        apply ((Finset.card_insert_le _ _).trans _)
        simp)
    · let old := (G.neighborFinset i).image (fun j => (j, (0 : Fin 5)))
      have hsub : (graph G).neighborFinset (i, 0) ⊆ insert (i, 1) old := by
        intro y hy
        rcases (adj_iff.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)) with h | h | h
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨y.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr h.2.2, Prod.ext rfl h.2.1.symm⟩)
        · have hy' : y.2 = 1 := by simpa [link, hi] using h.2
          have heq : y = (i, 1) := Prod.ext h.1.symm hy'
          rw [heq]
          exact Finset.mem_insert_self _ _
        · exact (by simpa using h.2.1 : False).elim
      have hold : old.card ≤ G.maxDegree :=
        Finset.card_image_le.trans ((G.card_neighborFinset_eq_degree i).le.trans
          (G.degree_le_maxDegree i))
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
        ((Nat.add_le_add_right hold 1).trans (le_max_left _ _)))
  · by_cases hra : a = 3 ∨ a = 4
    · have hne : a ≠ 1 ∧ a ≠ 2 := by
        rcases hra with rfl | rfl <;> decide
      let near := ((Finset.univ.erase (0 : Fin 5)).erase a).image (fun b => (i, b))
      let rails := railSet i a
      have hsub : (graph G).neighborFinset (i, a) ⊆ near ∪ rails := by
        intro y hy
        rcases (adj_iff.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)) with h | h | h
        · exact (ha h.1).elim
        · have hy' : y.2 ≠ 0 ∧ y.2 ≠ a := by
            simpa [link, ha, hne.1, hne.2, ne_comm] using h.2
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨y.2, by simp [hy'.1, hy'.2], Prod.ext h.1 rfl⟩)
        · apply Finset.mem_union_right _
          change y ∈ railSet i a
          unfold railSet
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.symm, h.2.2⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        ((Nat.add_le_add (railLocalCard i a ha) (railCard i a)).trans (le_max_right _ _)))
    · let near := (Finset.univ.erase a).image (fun b => (i, b))
      have hsub : (graph G).neighborFinset (i, a) ⊆ near := by
        intro y hy
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
        rcases adj_iff.mp hadj with h | h | h
        · exact (ha h.1).elim
        · have hne : y.2 ≠ a := by
            intro heq
            exact (graph G).loopless.irrefl _ (by rwa [Prod.ext h.1 heq.symm] at hadj)
          exact Finset.mem_image.mpr ⟨y.2, by simp [hne], Prod.ext h.1 rfl⟩
        · exact (hra h.2.1).elim
      exact (Finset.card_le_card hsub).trans ((localCard i a).trans
        ((by decide : 4 ≤ 5).trans (le_max_right _ _)))

theorem maxDegree_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (graph G).maxDegree ≤ max (G.maxDegree + 1) 5 :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ (degree_bound G)

#print axioms MRHost.maxDegree_bound

end MRHost
