import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace RedmondSunGap

def exceptional : List (ℕ × ℕ) :=
  [(8,9), (25,27), (32,36), (121,125), (2187,2197), (3125,3136),
   (32761,32768), (79507,79524), (97336,97344), (503284356,503284375)]

def perfectPower (x : ℕ) : Prop := ∃ b k : ℕ, 2 ≤ b ∧ 2 ≤ k ∧ b^k = x

/-- The open Redmond–Sun conjecture, in its ordered-pair formulation. -/
def Separation : Prop := ∀ x y : ℕ, x < y → perfectPower x → perfectPower y →
    (x,y) ∈ exceptional ∨ ∃ q : ℕ, q.Prime ∧ x < q ∧ q < y

noncomputable abbrev gap (i : ℕ) := Finset.Ioo (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime (i+1))

private theorem no_prime {i x : ℕ} (hx : x ∈ gap i) : ¬ x.Prime := by
  obtain ⟨lo,hi⟩ := Finset.mem_Ioo.mp hx
  exact fun h => lo.not_ge (Nat.le_nth_of_lt_nth_succ hi h)

private theorem power_of_gap {i x : ℕ} (hx : x ∈ gap i) (hp : IsPrimePow x) :
    perfectPower x := by
  obtain ⟨p,k,prime,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hp
  refine ⟨p,k,prime.two_le,?_,rfl⟩
  have hn : k ≠ 1 := by
    rintro rfl
    exact no_prime hx (by simpa using prime)
  omega

theorem pair_exception (rs : Separation) {i x y : ℕ}
    (hx : x ∈ (gap i).filter IsPrimePow) (hy : y ∈ (gap i).filter IsPrimePow)
    (lt : x < y) : (x,y) ∈ exceptional := by
  obtain ⟨gx,px⟩ := Finset.mem_filter.mp hx
  obtain ⟨gy,py⟩ := Finset.mem_filter.mp hy
  rcases rs x y lt (power_of_gap gx px) (power_of_gap gy py) with h | ⟨q,hq,hxq,hqy⟩
  · exact h
  · exact False.elim (no_prime (Finset.mem_Ioo.mpr
      ⟨(Finset.mem_Ioo.mp gx).1.trans hxq,hqy.trans (Finset.mem_Ioo.mp gy).2⟩) hq)

private theorem not_last : ¬ IsPrimePow 503284356 := by
  intro h
  have h6 : IsPrimePow 6 := h.dvd (by decide) (by decide)
  exact (by decide : ¬ IsPrimePow 6) h6

/-- The five exceptions having prime-power endpoints on both sides. -/
def primePairs : List (ℕ × ℕ) :=
  [(8,9), (25,27), (121,125), (2187,2197), (32761,32768)]

theorem pair_classified (rs : Separation) {i x y : ℕ}
    (hx : x ∈ (gap i).filter IsPrimePow) (hy : y ∈ (gap i).filter IsPrimePow)
    (lt : x < y) : (x,y) ∈ primePairs := by
  have pair := pair_exception rs hx hy lt
  have px := (Finset.mem_filter.mp hx).2
  have py := (Finset.mem_filter.mp hy).2
  have without {v d : ℕ} (hp : IsPrimePow v) (hd : d ∣ v) (hn : d ≠ 1)
      (bad : ¬ IsPrimePow d) : False := bad (hp.dvd hd hn)
  have n36 : ¬IsPrimePow 36 := fun h => without (d := 6) h (by decide) (by decide) (by decide)
  have n3136 : ¬IsPrimePow 3136 := fun h => without (d := 14) h (by decide) (by decide) (by decide)
  have n79524 : ¬IsPrimePow 79524 := fun h => without (d := 6) h (by decide) (by decide) (by decide)
  have n97336 : ¬IsPrimePow 97336 := fun h => without (d := 46) h (by decide) (by decide) (by decide)
  simp [exceptional] at pair
  simp [primePairs]
  rcases pair with a|a|a|a|a|a|a|a|a|a
  all_goals obtain ⟨rfl,rfl⟩ := a
  all_goals first | exact (by decide) | exact (n36 py).elim | exact (n3136 py).elim |
    exact (n79524 py).elim | exact (n97336 px).elim | exact (not_last px).elim

theorem tail_card_le_one (rs : Separation) {i : ℕ} (hi : 100000 ≤ i) :
    ((gap i).filter IsPrimePow).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have rule : ∀ x ∈ (gap i).filter IsPrimePow, ∀ y ∈ (gap i).filter IsPrimePow, ¬ x < y := by
    intro x hx y hy hlt
    obtain ⟨gx,px⟩ := Finset.mem_filter.mp hx
    have hlo := (Finset.mem_Ioo.mp gx).1
    have hi' : i ≤ Nat.nth Nat.Prime i := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _
    have big : 100000 < x := by omega
    have pair := pair_exception rs hx hy hlt
    have : x = 503284356 := by
      simp [exceptional] at pair
      omega
    exact not_last (this ▸ px)
  intro x hx y hy
  exact le_antisymm (le_of_not_gt (rule y hy x hx)) (le_of_not_gt (rule x hx y hy))

end RedmondSunGap
#print axioms RedmondSunGap.tail_card_le_one
