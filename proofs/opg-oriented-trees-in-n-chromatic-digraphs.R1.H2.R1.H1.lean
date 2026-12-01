import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1
import Mathlib

namespace BurrAux

/-- A smallest induced subgraph of chromatic number at least `n` loses this bound
when any vertex is deleted. -/
lemma criticalCore {V : Type} [Finite V] (G : SimpleGraph V) (n : ℕ)
    (hn : 1 ≤ n) (hG : (n : ℕ∞) ≤ G.chromaticNumber) :
    ∃ S : Set V, (n : ℕ∞) ≤ (G.induce S).chromaticNumber ∧
      ∀ v : S, ((G.induce S).induce {x | x ≠ v}).Colorable (n - 1) := by
  classical
  let := Fintype.ofFinite V
  let P (k : ℕ) := ∃ T : Finset V, T.card = k ∧
    (n : ℕ∞) ≤ (G.induce (T : Set V)).chromaticNumber
  have hex : ∃ k, P k := by
    refine ⟨Fintype.card V, Finset.univ, Finset.card_univ, hG.trans ?_⟩
    apply SimpleGraph.chromaticNumber_mono_of_hom
    exact {
      toFun := fun v => ⟨v, Finset.mem_univ v⟩
      map_rel' := fun h => h
    }
  obtain ⟨T, hcard, hT⟩ := Nat.find_spec hex
  refine ⟨(T : Set V), hT, ?_⟩
  intro v
  have hlt : (T.erase v.val).card < Nat.find hex := by
    rw [← hcard]
    exact Finset.card_erase_lt_of_mem v.property
  have hsmall : (G.induce (↑(T.erase v.val) : Set V)).chromaticNumber < (n : ℕ∞) := by
    apply lt_of_not_ge
    intro h
    exact Nat.not_lt_of_ge (Nat.find_min' hex ⟨T.erase v.val, rfl, h⟩) hlt
  have hnext : n = (n - 1) + 1 := by omega
  have hcol : (G.induce (↑(T.erase v.val) : Set V)).Colorable (n - 1) := by
    apply SimpleGraph.chromaticNumber_le_iff_colorable.mp
    rwa [hnext, Nat.cast_add, Nat.cast_one, ENat.lt_natCast_add_one_iff] at hsmall
  apply hcol.of_hom
  exact {
    toFun := fun x => ⟨x.val.val, Finset.mem_erase.mpr
      ⟨fun heq => x.property (Subtype.ext heq), x.val.property⟩⟩
    map_rel' := fun h => h
  }

end BurrAux

namespace BurrAux

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Every vertex of a graph with the given vertex-deletion colorings has degree at least
one less than the chromatic lower bound. -/
lemma criticalDegree [Fintype V] [DecidableRel G.Adj] {n : ℕ}
    (hn : 2 ≤ n) (hχ : (n : ℕ∞) ≤ G.chromaticNumber)
    (hdelete : ∀ v : V, (G.induce {x | x ≠ v}).Colorable (n - 1))
    (v : V) : n - 1 ≤ G.degree v := by
  classical
  obtain ⟨c⟩ := hdelete v
  let neighborColor (w : G.neighborSet v) : Fin (n - 1) :=
    c ⟨w, (show G.Adj v w from w.property).ne.symm⟩
  have hsurj : Function.Surjective neighborColor := by
    intro color
    by_contra! hmissing
    let extend (w : V) : Fin (n - 1) :=
      if hw : w = v then color else c ⟨w, hw⟩
    have hnear (w : V) (hw : G.Adj v w) : extend w ≠ color := by
      simpa [extend, hw.ne.symm, neighborColor] using
        hmissing ⟨w, hw⟩
    have hextend : G.Colorable (n - 1) := by
      refine ⟨Coloring.mk extend (fun {x y} hxy => ?_)⟩
      by_cases hx : x = v
      · subst x
        simpa [extend] using (hnear y hxy).symm
      by_cases hy : y = v
      · subst y
        simpa [extend] using hnear x hxy.symm
      · simpa [extend, hx, hy] using c.valid (show
          (G.induce {x | x ≠ v}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
    have hle := hχ.trans hextend.chromaticNumber_le
    exact (show ¬ ((n : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞)) by exact_mod_cast (show ¬ n ≤ n - 1 by omega)) hle
  simpa only [Fintype.card_fin, card_neighborSet_eq_degree] using
    Fintype.card_le_of_surjective neighborColor hsurj

/-- With the given deletion colorings, a single deleted vertex can be restored using a fresh
color. -/
lemma criticalChromaticNumber [Nonempty V] {n : ℕ}
    (hn : 2 ≤ n) (hχ : (n : ℕ∞) ≤ G.chromaticNumber)
    (hdelete : ∀ v : V, (G.induce {x | x ≠ v}).Colorable (n - 1)) :
    G.chromaticNumber = n := by
  classical
  have hn' : n - 1 + 1 = n := by omega
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨c⟩ := hdelete v
  let extend (x : V) : Fin (n - 1 + 1) :=
    if hx : x = v then Fin.last (n - 1) else (c ⟨x, hx⟩).castSucc
  have hextend : G.Colorable (n - 1 + 1) := by
    refine ⟨Coloring.mk extend (fun {x y} hxy => ?_)⟩
    by_cases hx : x = v
    · subst x
      exact Ne.symm (by simp [extend, hxy.ne.symm])
    by_cases hy : y = v
    · subst y
      simp [extend, hx]
    · simpa [extend, hx, hy] using c.valid (show
        (G.induce {x | x ≠ v}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
  exact le_antisymm (hn' ▸ hextend.chromaticNumber_le) hχ

end BurrAux

theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R1.H1 := by
  classical
  intro V _ G n hn hχ
  obtain ⟨S, hS, hdelete⟩ := BurrAux.criticalCore G n (by omega) hχ
  have hne : Nonempty S := by
    by_contra! hempty
    let _ : IsEmpty S := hempty
    have hzero : (G.induce S).Colorable 0 := ⟨SimpleGraph.Coloring.ofIsEmpty⟩
    have hle : (n : ℕ∞) ≤ (0 : ℕ) := hS.trans hzero.chromaticNumber_le
    have hnzero : n ≤ 0 := by exact_mod_cast hle
    omega
  refine ⟨S, @BurrAux.criticalChromaticNumber _ (G.induce S) hne n hn hS hdelete, hdelete, ?_⟩
  intro v
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
  exact BurrAux.criticalDegree (G.induce S) hn hS hdelete v

