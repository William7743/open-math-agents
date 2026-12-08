import TripleCriterion
import ReciprocalPowers
import Mathlib.NumberTheory.SumPrimeReciprocals

namespace OeisA80101

theorem summable_nonempty_gap_reciprocals
    (hpow : Summable (fun n : {x : ℕ // CompositePrimePow x} => 1 / (n.val : ℝ))) :
    Summable (fun i : ℕ => if (primePowGap i).Nonempty then
      1 / (Nat.nth Nat.Prime (i + 1) : ℝ) else 0) := by
  classical
  let nonemptyGaps : Set ℕ := {i | (primePowGap i).Nonempty}
  let witness (i : nonemptyGaps) : ℕ := i.property.choose
  have mem (i : nonemptyGaps) : witness i ∈ primePowGap i.val := i.property.choose_spec
  have bounds (i : nonemptyGaps) : Nat.nth Nat.Prime i.val < witness i ∧
      witness i < Nat.nth Nat.Prime (i.val + 1) :=
    Finset.mem_Ioo.mp (Finset.mem_filter.mp (mem i)).1
  let f (i : nonemptyGaps) : {x : ℕ // CompositePrimePow x} :=
    ⟨witness i, (Finset.mem_filter.mp (mem i)).2, fun hp =>
      (bounds i).1.not_ge (Nat.le_nth_of_lt_nth_succ (bounds i).2 hp)⟩
  have strictlyIncreasing : StrictMono f := by
    intro i j hij
    have hmono := Nat.nth_monotone Nat.infinite_setOfPred_prime
    exact (bounds i).2.trans_le (hmono (Nat.succ_le_of_lt hij)) |>.trans (bounds j).1
  have hsub : Summable (fun i : nonemptyGaps =>
      1 / (Nat.nth Nat.Prime (i.val + 1) : ℝ)) := by
    apply Summable.of_nonneg_of_le _ _ (hpow.comp_injective strictlyIncreasing.injective)
    · intro i
      positivity
    · intro i
      apply one_div_le_one_div_of_le
      · have hpos : 0 < witness i := Nat.zero_le _ |>.trans_lt (bounds i).1
        exact_mod_cast hpos
      · exact_mod_cast (bounds i).2.le
  refine ((summable_subtype_iff_indicator (s := nonemptyGaps)
    (f := fun i : ℕ => 1 / (Nat.nth Nat.Prime (i + 1) : ℝ))).mp hsub).congr (fun i => ?_)
  by_cases hi : i ∈ nonemptyGaps
  · rw [Set.indicator_of_mem hi]
    exact (if_pos (show (primePowGap i).Nonempty from hi)).symm
  · rw [Set.indicator_of_notMem hi]
    exact (if_neg (show ¬ (primePowGap i).Nonempty from hi)).symm

theorem not_summable_right_prime_reciprocals :
    ¬ Summable (fun i : ℕ => 1 / (Nat.nth Nat.Prime (i + 1) : ℝ)) := by
  intro h
  have hall := (summable_nat_add_iff (f := fun i : ℕ =>
    1 / (Nat.nth Nat.Prime i : ℝ)) 1).mp h
  let index (p : Nat.Primes) := Nat.count Nat.Prime p.val
  have hnth (p : Nat.Primes) : Nat.nth Nat.Prime (index p) = p.val :=
    Nat.nth_count p.property
  have hinj : Function.Injective index := by
    intro p q heq
    apply Subtype.ext
    rw [← hnth p, ← hnth q, heq]
  apply Nat.Primes.not_summable_one_div
  exact (hall.comp_injective hinj).congr (fun p => by simp [hnth p])

theorem infinite_empty_primePowGaps_of_summable
    (hpow : Summable (fun n : {x : ℕ // CompositePrimePow x} => 1 / (n.val : ℝ))) :
    Set.Infinite {i : ℕ | primePowGap i = ∅} := by
  classical
  intro hfinite
  let emptyPart (i : ℕ) : ℝ := if primePowGap i = ∅ then
    1 / (Nat.nth Nat.Prime (i + 1) : ℝ) else 0
  have hsupport : (Function.support emptyPart).Finite := by
    apply hfinite.subset
    intro i hi
    by_contra! hne
    exact hi (if_neg hne)
  have he : Summable emptyPart := summable_of_hasFiniteSupport hsupport
  refine not_summable_right_prime_reciprocals
    (((summable_nonempty_gap_reciprocals hpow).add he).congr ?_)
  intro i
  by_cases h : (primePowGap i).Nonempty
  · simp only [emptyPart, if_pos h, if_neg h.ne_empty, add_zero]
  · simp only [emptyPart, if_neg h, if_pos (Finset.not_nonempty_iff_eq_empty.mp h), zero_add]

theorem infinite_empty_primePowGaps : Set.Infinite {i : ℕ | primePowGap i = ∅} :=
  infinite_empty_primePowGaps_of_summable summable_reciprocal_compositePrimePowers

end OeisA80101

#print axioms OeisA80101.summable_nonempty_gap_reciprocals
#print axioms OeisA80101.not_summable_right_prime_reciprocals
#print axioms OeisA80101.infinite_empty_primePowGaps_of_summable
#print axioms OeisA80101.infinite_empty_primePowGaps
