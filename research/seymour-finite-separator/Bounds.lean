import Labels
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finset.Lattice.Fold

namespace MinorLabels

/-- A sequence of colored graphs of bounded size repeats a graph with the same labels. -/
theorem exists_lt_eq_of_bounded_size {k : ℕ} (f : ℕ → Colored k)
    (h : ∃ K, ∀ i, (f i).n ≤ K) : ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨K, hK⟩ := h
  let Code := Σ n : Fin (K + 1), SimpleGraph (Fin n.val) × (Fin n.val → Fin k)
  let encode (i : ℕ) : Code :=
    ⟨⟨(f i).n, Nat.lt_succ_of_le (hK i)⟩, (f i).graph, (f i).label⟩
  let decode (c : Code) : Colored k := ⟨c.1.val, c.2.1, c.2.2⟩
  have : Finite Code := by
    dsimp [Code]
    infer_instance
  obtain ⟨i, j, hij, heq⟩ :=
    Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := encode) (fun _ => Set.mem_univ _)
  exact ⟨i, j, hij, congrArg decode heq⟩

/-- Every sequence of colored graphs with unbounded sizes has a subsequence of increasing sizes. -/
theorem exists_strictMono_size_subsequence {k : ℕ} (f : ℕ → Colored k)
    (h : ¬ ∃ K, ∀ i, (f i).n ≤ K) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ StrictMono (fun i => (f (s i)).n) := by
  classical
  have next (i : ℕ) : ∃ j, i < j ∧ (f i).n < (f j).n := by
    let K := (Finset.range (i + 1)).sup (fun j => (f j).n)
    have hK {j : ℕ} (hj : j ≤ i) : (f j).n ≤ K :=
      Finset.le_sup (f := fun j => (f j).n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    obtain ⟨j, hj⟩ : ∃ j, ¬ (f j).n ≤ K := Classical.not_forall.mp (fun h' => h ⟨K, h'⟩)
    exact ⟨j, lt_of_not_ge (fun hji => hj (hK hji)), (hK le_rfl).trans_lt (lt_of_not_ge hj)⟩
  choose step hstep using next
  let s (i : ℕ) : ℕ := Nat.rec 0 (fun _ j => step j) i
  exact ⟨s, strictMono_nat_of_lt_succ (fun i => (hstep (s i)).1),
    strictMono_nat_of_lt_succ (fun i => (hstep (s i)).2)⟩

end MinorLabels
