import SheehanFamily

/-! Every graph in the parity-dependent chord family is 4-regular. -/

namespace SheehanFamily

open SimpleGraph

instance graphDecidableAdj (k : ℕ) : DecidableRel (graph k).Adj := by
  unfold graph chords
  infer_instance

private def chordStep {k : ℕ} (x : Fin (2 * k + 10)) : Fin (2 * k + 10) :=
  if x.val % 2 = 0 then 2 else 4

private theorem chordStep_val {k : ℕ} (x : Fin (2 * k + 10)) :
    (chordStep x).val = 2 ∨ (chordStep x).val = 4 := by
  unfold chordStep
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem parity_add_step {k : ℕ} (x y : Fin (2 * k + 10)) :
    (y + chordStep x).val % 2 = y.val % 2 := by
  have hdvd : 2 ∣ 2 * k + 10 := ⟨k + 5, by omega⟩
  have heven : (chordStep x).val % 2 = 0 := by
    rcases chordStep_val x with h | h <;> simp [h]
  rw [Fin.val_add, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, heven]
  simp

private theorem chords_adj_step {k : ℕ} (x y : Fin (2 * k + 10)) :
    (chords k).Adj x y ↔ y = x + chordStep x ∨ y = x - chordStep x := by
  have htranslate (u : Fin (2 * k + 10)) :
      (if u.val % 2 = 0 then u + 2 else u + 4) = u + chordStep u := by
    unfold chordStep
    split_ifs <;> rfl
  simp only [chords, fromRel_adj, htranslate]
  constructor
  · rintro ⟨_, h | h⟩
    · exact Or.inl h
    · have hp : x.val % 2 = y.val % 2 := by rw [h]; exact parity_add_step y y
      have hs : chordStep x = chordStep y := by simp [chordStep, hp]
      exact Or.inr (eq_sub_iff_add_eq.mpr (by rw [hs, ← h]))
  · intro hy
    have hn : chordStep x ≠ 0 := by
      intro h
      rcases chordStep_val x with hv | hv <;> simp [h] at hv
    have hshift : x + chordStep x ≠ x := by
      intro h
      apply hn
      exact add_left_cancel (show x + chordStep x = x + 0 by simpa only [add_zero] using h)
    refine ⟨?_, ?_⟩
    · rintro rfl
      rcases hy with h | h
      · exact hshift h.symm
      · exact hshift (eq_sub_iff_add_eq.mp h)
    · rcases hy with h | h
      · exact Or.inl h
      · have hxy : y + chordStep x = x := eq_sub_iff_add_eq.mp h
        have hp : x.val % 2 = y.val % 2 := by rw [← hxy]; exact parity_add_step x y
        have hs : chordStep x = chordStep y := by simp [chordStep, hp]
        exact Or.inr (by rw [← hs, hxy])

/-- Rim edges go one step in either direction. Chord steps are two or four by parity. -/
theorem graph_neighbors (k : ℕ) (x : Fin (2 * k + 10)) :
    (graph k).neighborFinset x =
      {x + 1, x - 1, x + (if x.val % 2 = 0 then 2 else 4),
        x - (if x.val % 2 = 0 then 2 else 4)} := by
  change _ = {x + 1, x - 1, x + chordStep x, x - chordStep x}
  ext y
  have hrim : (cycleGraph (2 * k + 10)).Adj x y ↔ y = x - 1 ∨ y = x + 1 := by
    change y ∈ (cycleGraph (2 * k + 10)).neighborSet x ↔ _
    rw [cycleGraph_neighborSet]
    simp
  rw [mem_neighborFinset]
  simp only [graph, sup_adj, hrim, chords_adj_step,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The parity-dependent chord family has degree four at every vertex. -/
theorem graph_degree (k : ℕ) (x : Fin (2 * k + 10)) : (graph k).degree x = 4 := by
  rw [← card_neighborFinset_eq_degree, graph_neighbors]
  change ({x + 1, x - 1, x + chordStep x, x - chordStep x} : Finset _).card = 4
  let d := chordStep x
  change ({x + 1, x - 1, x + d, x - d} : Finset _).card = 4
  simp only [sub_eq_add_neg]
  have hd : d.val = 2 ∨ d.val = 4 := chordStep_val x
  have hn1 : (-1 : Fin (2 * k + 10)).val = 2 * k + 9 := Fin.coe_neg_one
  have hnd : (-d).val = 2 * k + 10 - d.val := by
    rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
  have offset_ne (a b : Fin (2 * k + 10)) (hne : a.val ≠ b.val) : x + a ≠ x + b :=
    fun h => hne (congrArg Fin.val (add_left_cancel h))
  have h12 := offset_ne 1 (-1) (by rw [Fin.val_one, hn1]; omega)
  have h13 := offset_ne 1 d (by rw [Fin.val_one]; omega)
  have h14 := offset_ne 1 (-d) (by rw [Fin.val_one, hnd]; omega)
  have h23 := offset_ne (-1) d (by rw [hn1]; omega)
  have h24 := offset_ne (-1) (-d) (by rw [hn1, hnd]; omega)
  have h34 := offset_ne d (-d) (by rw [hnd]; omega)
  simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]

end SheehanFamily

#print axioms SheehanFamily.graph_degree
