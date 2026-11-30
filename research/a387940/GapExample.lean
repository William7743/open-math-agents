import GapSpectrum

/-! Kernel check of the largest first offset found in the million-input scan. -/
namespace GapExample

/-- Each entry above index one is a proper divisor of the index or its translate. -/
private def divisors : Array ℕ :=
  #[0, 0, 2, 23, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 31, 2, 3,
    2, 3, 2, 13, 2, 3, 2, 3, 2, 107, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3,
    2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 1213, 2, 3, 2, 3, 2, 97,
    2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3,
    2, 3, 2, 433, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3,
    2, 5, 2, 3, 2, 3, 2, 17, 2, 3, 2, 3, 2, 797, 2, 3, 2, 3, 2, 7,
    2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 601, 2, 3,
    2, 3, 2, 11, 2, 3, 2, 3, 2, 709, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3,
    2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 13,
    2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 149, 2, 3,
    2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3,
    2, 5, 2, 3, 2, 3, 2, 71, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 1181,
    2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3,
    2, 3, 2, 569, 2, 3, 2, 3, 2, 1019, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3,
    2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 43, 2, 3, 2, 3, 2, 7,
    2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 61, 2, 3,
    2, 3, 2, 17, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3,
    2, 5, 2, 3, 2, 3, 2, 83, 2, 3, 2, 3, 2, 29, 2, 3, 2, 3, 2, 367,
    2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 13, 2, 3,
    2, 3, 2, 7, 2, 3, 2, 3, 2, 31, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3,
    2, 5, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 89,
    2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 19, 2, 3,
    2, 3, 2, 109, 2, 3, 2, 3, 2, 281, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3,
    2, 5, 2, 3, 2, 3, 2, 7, 2, 3, 2, 3, 2, 11, 2, 3, 2, 3, 2, 499,
    2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 5, 2, 3, 2, 3, 2, 7, 2, 3,
    2, 3, 2]

set_option maxRecDepth 10000 in
private theorem no_smaller_pair (i : Fin 503) :
    ¬ (i.val.Prime ∧ (1514984+i.val).Prime) := by
  have cert : ((List.range 503).all fun j =>
      let d := divisors[j]!
      decide (j < 2 ∨ (1 < d ∧ ((d < j ∧ j % d = 0) ∨
        (d < 1514984+j ∧ (1514984+j) % d = 0))))) = true := by decide +kernel
  have h := List.all_eq_true.mp cert i.val (List.mem_range.mpr i.isLt)
  simp only [decide_eq_true_eq] at h
  intro ⟨hp,hq⟩
  have exclude {p d : ℕ} (prime : p.Prime) (hd : 1 < d) (hlt : d < p)
      (hzero : p % d = 0) : False := by
    rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero hzero) with h | h <;> omega
  rcases h with hi | ⟨hd,⟨hlt,hm⟩ | ⟨hlt,hm⟩⟩
  · exact (not_lt_of_ge hp.two_le) hi
  · exact exclude hp hd hlt hm
  · exact exclude hq hd hlt hm

theorem first503 : GapSpectrum.First 757492 503 := by
  refine ⟨?_,?_⟩
  · exact (GapClassification.squarefree_semiprime_gap_iff (by decide) (by decide)).mpr
      (Or.inr ⟨by norm_num, by norm_num⟩)
  · intro t ht hv
    by_cases hz : t=0
    · subst t
      simpa [GapSpectrum.value] using hv.2.1
    have hh := (GapClassification.squarefree_semiprime_gap_iff
        (n := 757492) (by decide) (Nat.pos_of_ne_zero hz)).mp hv
    rcases hh with ⟨rfl,_,direct⟩ | pair
    · have h := GapUnit.isOneOrPrimeOfProperDvdSemiprime
          (g := 15) (x := 1514985) (by decide) (by decide) direct
      norm_num at h
    · exact no_smaller_pair ⟨t,ht⟩ pair

theorem least_value : IsLeast
    {k : ℕ | Squarefree k ∧ k.IsSemiprime ∧ IsSquare (757492^2+k)} 762289961 :=
  (GapSpectrum.first_iff_least 757492 503 (by decide)).mp first503

end GapExample

#print axioms GapExample.least_value