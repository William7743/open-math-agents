import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

namespace PrimeGapRuns

/-- A set carrying finite mass under a decreasing divergent weight misses
arbitrarily long intervals arbitrarily far along the natural numbers. -/
theorem exists_run {u : ℕ → ℝ} {A : ℕ → Prop} [DecidablePred A]
    (positive : ∀ n, 0 ≤ u n) (decreasing : Antitone u) (diverges : ¬Summable u)
    (sparse : Summable (fun n => if A n then u n else 0)) (B L : ℕ) :
    ∃ k ≥ B, ∀ j < L, ¬A (k+j) := by
  by_contra! meets
  let f : ℕ → ℝ := fun n => if A n then u n else 0
  have pos (i : ℕ) : 0 ≤ f i := by
    dsimp [f]
    split <;> simp_all
  have shifts (t : ℕ) : Summable (fun n : ℕ => f (n+t)) := (summable_nat_add_iff t).mpr sparse
  have sum_ok : Summable (fun n : ℕ => ∑ j ∈ Finset.range L, f (n+B+j)) := by
    apply summable_sum
    intro j _
    simpa only [Nat.add_assoc] using shifts (B+j)
  have bounded : Summable (fun n : ℕ => u (n+(B+L))) := by
    apply Summable.of_nonneg_of_le (fun n => positive _) _ sum_ok
    intro n
    obtain ⟨j,hj,hit⟩ := meets (n+B) (by omega)
    have term : u (n+(B+L)) ≤ f (n+B+j) := by
      simp only [f,if_pos hit]
      exact decreasing (by omega)
    exact term.trans (Finset.single_le_sum (fun a _ => pos (n+B+a)) (Finset.mem_range.mpr hj))
  exact diverges ((summable_nat_add_iff (B+L)).mp bounded)
end PrimeGapRuns
#print axioms PrimeGapRuns.exists_run
