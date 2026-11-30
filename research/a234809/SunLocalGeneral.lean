import Mathlib

namespace SunLocalGeneral

def GoodModThree (r n : ℤ) : Prop :=
  ¬ ((r % 3 = 0 ∧ n % 3 = 0) ∨ (r % 3 = 1 ∧ n % 3 = 2))

theorem no_prime_obstruction (r n : ℤ) (hr : Odd r) (hn : Even n) (hgood : GoodModThree r n) (p : ℕ) (hp : p.Prime) :
    ∃ s : ℤ, 0 < s ∧ s < p ∧
      ¬ (p : ℤ) ∣ s ∧ ¬ (p : ℤ) ∣ (2*s+2*r-1) ∧ ¬ (p : ℤ) ∣ (n+1-r-s) := by
  have hp2 := hp.two_le
  rcases eq_or_ne p 2 with rfl | h2
  · obtain ⟨k, hk⟩ := hn
    obtain ⟨j, hj⟩ := hr
    refine ⟨1, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> omega
  rcases eq_or_ne p 3 with rfl | h3
  · unfold GoodModThree at hgood
    by_cases hm : (3 : ℤ) ∣ (2*1+2*r-1)
    · refine ⟨2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> omega
    by_cases hl : (3 : ℤ) ∣ (n+1-r-1)
    · refine ⟨2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> omega
    · exact ⟨1, by norm_num, by norm_num, by norm_num, hm, hl⟩

  have hp4 : (4 : ℤ) ≤ p := by omega
  have small : ∀ a : ℤ, 0 < a → a < p → ¬ (p : ℤ) ∣ a := by
    intro a ha hb hd
    exact (not_le_of_gt hb) (Int.le_of_dvd ha hd)
  have middle : ∀ a b : ℤ, 0 < b-a → b-a ≤ 2 →
      2*(b-a) < p → (p : ℤ) ∣ (2*a+2*r-1) → ¬ (p : ℤ) ∣ (2*b+2*r-1) := by
    intro a b hab _ hc ha hb
    apply small (2*(b-a)) (by omega) hc
    rw [show 2*(b-a) = (2*b+2*r-1)-(2*a+2*r-1) by ring]
    exact dvd_sub hb ha
  have last : ∀ a b : ℤ, 0 < b-a → b-a < p →
      (p : ℤ) ∣ (n+1-r-a) → ¬ (p : ℤ) ∣ (n+1-r-b) := by
    intro a b hab hc ha hb
    apply small (b-a) hab hc
    rw [show b-a = (n+1-r-a)-(n+1-r-b) by ring]
    exact dvd_sub ha hb
  have hp5 : (5 : ℤ) ≤ p := by
    by_contra! h
    have he : p = 4 := by omega
    subst p
    norm_num at hp
  have witness : ∀ s : ℤ, 0 < s → s < p → ¬ (p : ℤ) ∣ (2*s+2*r-1) →
      ¬ (p : ℤ) ∣ (n+1-r-s) → ∃ s : ℤ, 0 < s ∧ s < p ∧
      ¬ (p : ℤ) ∣ s ∧ ¬ (p : ℤ) ∣ (2*s+2*r-1) ∧ ¬ (p : ℤ) ∣ (n+1-r-s) :=
    fun s ha hb hm hl => ⟨s, ha, hb, small s ha hb, hm, hl⟩
  by_cases m1 : (p : ℤ) ∣ (2*1+2*r-1)
  · by_cases l2 : (p : ℤ) ∣ (n+1-r-2)
    · exact witness 3 (by omega) (by omega) (middle 1 3 (by omega) (by omega) (by omega) m1)
        (last 2 3 (by omega) (by omega) l2)
    · exact witness 2 (by omega) (by omega) (middle 1 2 (by omega) (by omega) (by omega) m1) l2
  · by_cases l1 : (p : ℤ) ∣ (n+1-r-1)
    · by_cases m2 : (p : ℤ) ∣ (2*2+2*r-1)
      · exact witness 3 (by omega) (by omega) (middle 2 3 (by omega) (by omega) (by omega) m2)
          (last 1 3 (by omega) (by omega) l1)
      · exact witness 2 (by omega) (by omega) m2 (last 1 2 (by omega) (by omega) l1)
    · exact witness 1 (by omega) (by omega) m1 l1

/-- A simultaneous admissible residue for every positive modulus. -/
theorem exists_coprime_residue (r n : ℤ) (hr : Odd r) (hn : Even n) (hgood : GoodModThree r n) (M : ℕ) (hM : M ≠ 0) :
    ∃ s : ℕ, s < M ∧ s.Coprime M ∧
      (2*(s : ℤ)+(2*r-1)).natAbs.Coprime M ∧ (n+1-r-(s : ℤ)).natAbs.Coprime M := by
  classical
  have local_nat (p : ℕ) (hp : p.Prime) : ∃ s : ℕ,
      ¬ (p : ℤ) ∣ (s : ℤ) ∧
      ¬ (p : ℤ) ∣ (2*(s : ℤ)+(2*r-1)) ∧ ¬ (p : ℤ) ∣ (n+1-r-(s : ℤ)) := by
    obtain ⟨u, hu, _, h₁, h₂, h₃⟩ := no_prime_obstruction r n hr hn hgood p hp
    exact ⟨u.toNat, by rw [Int.toNat_of_nonneg hu.le]; exact ⟨h₁, by simpa [← add_assoc, sub_eq_add_neg] using h₂, h₃⟩⟩
  have prime_mem (p : ℕ) (hp : p ∈ M.primeFactors) : p.Prime :=
    (Nat.mem_primeFactors.mp hp).1
  let a (p : ℕ) : ℕ := if hp : p.Prime then (local_nat p hp).choose else 0
  have good (p : ℕ) (hp : p.Prime) :
      ¬ (p : ℤ) ∣ (a p : ℤ) ∧
      ¬ (p : ℤ) ∣ (2*(a p : ℤ)+(2*r-1)) ∧ ¬ (p : ℤ) ∣ (n+1-r-(a p : ℤ)) := by
    simpa [a, hp] using (local_nat p hp).choose_spec
  have nz : ∀ p ∈ M.primeFactors, p ≠ 0 := fun p hp => (prime_mem p hp).ne_zero
  have pair : Set.Pairwise (↑M.primeFactors : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (prime_mem p hp) (prime_mem q hq)).2 hne
  let s := Nat.chineseRemainderOfFinset a id M.primeFactors nz pair
  have rem (p : ℕ) (hp : p.Prime) (hd : p ∣ M) :
      (s : ℤ) ≡ (a p : ℤ) [ZMOD (p : ℤ)] :=
    Int.natCast_modEq_iff.mpr (s.property p (Nat.mem_primeFactors.mpr ⟨hp, hd, hM⟩))
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · have hlt := Nat.chineseRemainderOfFinset_lt_prod a id nz pair
    exact lt_of_lt_of_le hlt (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.prod_primeFactors_dvd M))
  · by_contra h
    obtain ⟨p, hp, hs, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (good p hp).1 ((rem p hp hd).dvd_iff.mp (Int.natCast_dvd_natCast.mpr hs))
  · by_contra h
    obtain ⟨p, hp, hs, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have he := ((Int.ModEq.refl (2 : ℤ)).mul (rem p hp hd)).add (Int.ModEq.refl (2*r-1))
    exact (good p hp).2.1 (he.dvd_iff.mp (Int.natCast_dvd.mpr hs))
  · by_contra h
    obtain ⟨p, hp, hs, hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have he := (Int.ModEq.refl (n+1-r)).sub (rem p hp hd)
    exact (good p hp).2.2 (he.dvd_iff.mp (Int.natCast_dvd.mpr hs))

/-- The only obstructions to admissibility are the two residue pairs modulo three. -/
theorem exists_coprime_residue_iff (r n : ℤ) (hr : Odd r) (hn : Even n) :
    (∀ M : ℕ, M ≠ 0 → ∃ s : ℕ, s < M ∧ s.Coprime M ∧
      (2*(s : ℤ)+(2*r-1)).natAbs.Coprime M ∧ (n+1-r-(s : ℤ)).natAbs.Coprime M) ↔
    GoodModThree r n := by
  constructor
  · intro hall
    obtain ⟨s, hs, h₁, h₂, h₃⟩ := hall 3 (by decide)
    have prime3 : Nat.Prime 3 := by decide
    have hd₁ := prime3.coprime_iff_not_dvd.mp h₁.symm
    have hd₂ := prime3.coprime_iff_not_dvd.mp h₂.symm
    have hd₃ := prime3.coprime_iff_not_dvd.mp h₃.symm
    have hi₁ : ¬ (3 : ℤ) ∣ (s : ℤ) :=
      fun h => hd₁ (Int.natCast_dvd_natCast.mp h)
    have hi₂ : ¬ (3 : ℤ) ∣ (2*(s : ℤ)+(2*r-1)) :=
      fun h => hd₂ (Int.natCast_dvd.mp h)
    have hi₃ : ¬ (3 : ℤ) ∣ (n+1-r-(s : ℤ)) :=
      fun h => hd₃ (Int.natCast_dvd.mp h)
    have hsmall : s = 1 ∨ s = 2 := by omega
    clear hall h₁ h₂ h₃ hd₁ hd₂ hd₃
    unfold GoodModThree
    rcases hsmall with rfl | rfl <;> omega
  · intro h M hM
    exact exists_coprime_residue r n hr hn h M hM

#print axioms exists_coprime_residue_iff
#print axioms no_prime_obstruction
#print axioms exists_coprime_residue
end SunLocalGeneral



