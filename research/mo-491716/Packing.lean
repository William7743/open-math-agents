import Mathlib

namespace RepeatedDenominatorPacking

/-- Ordered pairs of multisets with the prescribed sizes and disjoint supports. -/
def Pairs (α : Type*) (n j : ℕ) :=
  {p : Sym α (n - j) × Sym α j //
    Disjoint (p.1 : Multiset α) (p.2 : Multiset α)}

instance {α : Type*} [Finite α] {n j : ℕ} : Finite (Pairs α n j) :=
  inferInstanceAs (Finite (Subtype _))

/-- The count includes multisets with repetitions in either coordinate. -/
noncomputable def pairCount (α : Type*) (n j : ℕ) : ℕ :=
  Nat.card (Pairs α n j)

variable {α G : Type*} [AddCommGroup G] {n j : ℕ}

def weightSum (w : α → G) (s : Multiset α) : G :=
  (s.map w).sum

def difference (w : α → G) (p : Pairs α n j) : G :=
  weightSum w p.val.1 - weightSum w p.val.2

private theorem disjoint_eq_of_cross_add {a b c d : Multiset α}
    (hab : Disjoint a b) (hcd : Disjoint c d) (h : a + d = c + b) :
    a = c ∧ b = d := by
  classical
  have counts (x : α) : a.count x = c.count x ∧ b.count x = d.count x := by
    have hs := congrArg (Multiset.count x) h
    simp only [Multiset.count_add] at hs
    have hz₁ : a.count x = 0 ∨ b.count x = 0 := by
      by_cases hx : x ∈ a
      · exact Or.inr (Multiset.count_eq_zero_of_notMem (Multiset.disjoint_left.mp hab hx))
      · exact Or.inl (Multiset.count_eq_zero_of_notMem hx)
    have hz₂ : c.count x = 0 ∨ d.count x = 0 := by
      by_cases hx : x ∈ c
      · exact Or.inr (Multiset.count_eq_zero_of_notMem (Multiset.disjoint_left.mp hcd hx))
      · exact Or.inl (Multiset.count_eq_zero_of_notMem hx)
    rcases hz₁ with h₁ | h₁ <;> rcases hz₂ with h₂ | h₂ <;> omega
  exact ⟨Multiset.ext.mpr (fun x => (counts x).1), Multiset.ext.mpr (fun x => (counts x).2)⟩

theorem difference_injective (w : α → G) (hj : j ≤ n)
    (hw : Function.Injective (fun s : Sym α n => weightSum w s)) :
    Function.Injective (difference (n := n) (j := j) w) := by
  intro p q hpq
  let s : Sym α n := ⟨(p.val.1 : Multiset α) + (q.val.2 : Multiset α), by
    rw [Multiset.card_add, Sym.card_coe, Sym.card_coe, Nat.sub_add_cancel hj]⟩
  let t : Sym α n := ⟨(q.val.1 : Multiset α) + (p.val.2 : Multiset α), by
    rw [Multiset.card_add, Sym.card_coe, Sym.card_coe, Nat.sub_add_cancel hj]⟩
  have hs : weightSum w s = weightSum w t := by
    change weightSum w ((p.val.1 : Multiset α) + (q.val.2 : Multiset α)) =
      weightSum w ((q.val.1 : Multiset α) + (p.val.2 : Multiset α))
    simp only [weightSum, Multiset.map_add, Multiset.sum_add]
    exact sub_eq_sub_iff_add_eq_add.mp hpq
  have hcross : (p.val.1 : Multiset α) + (q.val.2 : Multiset α) =
      (q.val.1 : Multiset α) + (p.val.2 : Multiset α) :=
    congrArg (fun u : Sym α n => (u : Multiset α)) (hw hs)
  obtain ⟨h₁, h₂⟩ := disjoint_eq_of_cross_add p.property q.property hcross
  exact Subtype.ext (Prod.ext (Sym.ext h₁) (Sym.ext h₂))

theorem pairCount_le_card [Finite G] (w : α → G) (hj : j ≤ n)
    (hw : Function.Injective (fun s : Sym α n => weightSum w s)) :
    pairCount α n j ≤ Nat.card G :=
  Nat.card_le_card_of_injective _ (difference_injective w hj hw)

#print axioms difference_injective
#print axioms pairCount_le_card

end RepeatedDenominatorPacking
