import Packing

namespace RepeatedDenominatorPacking

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

private abbrev Supports (α : Type*) [Fintype α] [DecidableEq α] (s : ℕ) :=
  (Finset.univ : Finset α).powersetCard s

private abbrev Choices (n j : ℕ) (t : Finset α) :=
  Sym (↥tᶜ) (n - j) × Sym (↥t) (j - t.card)

private def fromSupport {n j : ℕ} (t : Finset α) (ht : t.card ≤ j)
    (u : Choices n j t) : Pairs α n j := by
  let a := u.1.map (fun x : ↥tᶜ => (x : α))
  let extra := (u.2 : Multiset ↥t).map (fun x : ↥t => (x : α))
  let b : Sym α j := ⟨t.val + extra, by
    rw [Multiset.card_add]
    change t.card + (Multiset.map Subtype.val (u.2 : Multiset ↥t)).card = j
    rw [Multiset.card_map, Sym.card_coe, Nat.add_sub_of_le ht]⟩
  refine ⟨(a, b), Multiset.disjoint_left.mpr ?_⟩
  intro x hxa hxb
  obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hxa
  have hxc : x ∈ tᶜ := hy ▸ y.property
  have hx : x ∈ t := by
    rcases Multiset.mem_add.mp hxb with hx | hx
    · exact hx
    · obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hx
      exact hy ▸ y.property
  exact (Finset.mem_compl.mp hxc) hx

private theorem fromSupport_support {n j : ℕ} (t : Finset α) (ht : t.card ≤ j)
    (u : Choices n j t) :
    ((fromSupport t ht u).val.2 : Multiset α).toFinset = t := by
  ext x
  rw [Multiset.mem_toFinset]
  change x ∈ t.val + (u.2 : Multiset ↥t).map Subtype.val ↔ x ∈ t
  rw [Multiset.mem_add]
  constructor
  · rintro (hx | hx)
    · exact hx
    · obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hx
      exact hy ▸ y.property
  · exact Or.inl

private theorem fromSupport_injective {n j : ℕ} (t : Finset α) (ht : t.card ≤ j) :
    Function.Injective (fromSupport (n := n) t ht) := by
  intro u v h
  apply Prod.ext
  · apply Sym.map_injective (f := fun x : ↥tᶜ => (x : α)) Subtype.val_injective
    exact congrArg (fun q : Pairs α n j => q.val.1) h
  · apply Sym.ext
    apply Multiset.map_injective (f := fun x : ↥t => (x : α)) Subtype.val_injective
    have hc := congrArg (fun q : Pairs α n j => (q.val.2 : Multiset α)) h
    change t.val + (u.2 : Multiset ↥t).map Subtype.val =
      t.val + (v.2 : Multiset ↥t).map Subtype.val at hc
    exact add_left_cancel hc

private theorem support_card {s : ℕ} (t : ↥(Supports α s)) : t.val.card = s :=
  (Finset.mem_powersetCard.mp t.property).2

private abbrev AllChoices (α : Type*) [Fintype α] [DecidableEq α] (n j : ℕ) :=
  Σ s : Fin (j + 1), Σ t : ↥(Supports α s.val), Choices n j t.val

private def fromChoices {n j : ℕ} (u : AllChoices α n j) : Pairs α n j :=
  fromSupport u.2.1.val ((support_card u.2.1).trans_le (Nat.le_of_lt_succ u.1.isLt)) u.2.2

private theorem fromChoices_injective {n j : ℕ} :
    Function.Injective (fromChoices (α := α) (n := n) (j := j)) := by
  rintro ⟨s, t, u⟩ ⟨s', t', u'⟩ h
  have ht : t.val = t'.val := by
    have hs := congrArg (fun q : Pairs α n j => (q.val.2 : Multiset α).toFinset) h
    exact (fromSupport_support _ _ _).symm.trans (hs.trans (fromSupport_support _ _ _))
  have hs : s = s' := Fin.ext ((support_card t).symm.trans ((congrArg Finset.card ht).trans (support_card t')))
  subst s'
  have ht' : t = t' := Subtype.ext ht
  subst t'
  have hu : u = u' := fromSupport_injective _ _ h
  subst u'
  rfl

omit [Fintype α] [DecidableEq α] in
private theorem map_from_support {β : Type*} {k : ℕ} {f : β → α}
    (a : Sym α k)
    (ha : ∀ x ∈ a, ∃ y, f y = x) :
    ∃ b : Sym β k, b.map f = a := by
  classical
  let b := a.attach.map (fun x => Classical.choose (ha x.val x.property))
  refine ⟨b, ?_⟩
  change (a.attach.map _).map f = a
  rw [Sym.map_map]
  refine Eq.trans (Sym.map_congr ?_) (Sym.attach_map_coe a)
  intro x _
  exact Classical.choose_spec (ha x.val x.property)

private theorem fromChoices_surjective {n j : ℕ} :
    Function.Surjective (fromChoices (α := α) (n := n) (j := j)) := by
  intro p
  let a := p.val.1
  let b := p.val.2
  let t := (b : Multiset α).toFinset
  have ht : t.val ≤ (b : Multiset α) := by
    change (b : Multiset α).toFinset.val ≤ _
    rw [Multiset.toFinset_val]
    exact Multiset.dedup_le _
  have hj : t.card ≤ j := by
    exact (Multiset.card_le_card ht).trans_eq (Sym.card_coe (s := b))
  let s : Fin (j + 1) := ⟨t.card, Nat.lt_succ_of_le hj⟩
  let ts : ↥(Supports α s.val) :=
    ⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  let extra : Sym α (j-t.card) :=
    ⟨(b : Multiset α) - t.val, by rw [Multiset.card_sub ht, Sym.card_coe]; rfl⟩
  obtain ⟨a', hₐ⟩ := map_from_support (f := fun x : ↥tᶜ => (x : α))
    a (by
      intro x hx
      refine ⟨⟨x, Finset.mem_compl.mpr ?_⟩, rfl⟩
      exact fun h => (Multiset.disjoint_left.mp p.property hx) (Multiset.mem_toFinset.mp h))
  obtain ⟨extra', hₑ⟩ := map_from_support (f := fun x : ↥t => (x : α))
    extra (by
      intro x hx
      exact ⟨⟨x, Multiset.mem_toFinset.mpr
        (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx)⟩, rfl⟩)
  refine ⟨⟨s, ts, a', extra'⟩, Subtype.ext (Prod.ext hₐ (Sym.ext ?_))⟩
  change t.val + (extra' : Multiset ↥t).map Subtype.val = (b : Multiset α)
  rw [← Sym.coe_map, hₑ]
  exact (add_comm _ _).trans (Multiset.sub_add_cancel ht)

private theorem card_allChoices (n j : ℕ) :
    (∑ s : Fin (j + 1), (Fintype.card α).choose s.val *
      ((Fintype.card α - s.val).multichoose (n-j) * s.val.multichoose (j-s.val))) =
      Fintype.card (AllChoices α n j) := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.card_sigma]
  simp only [Choices, Fintype.card_prod, Sym.card_sym_eq_multichoose, Fintype.card_coe,
    Finset.card_compl, support_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Supports, Finset.card_powersetCard, Nat.cast_id]

/-- Count all disjoint multiset pairs by the size of the denominator support. -/
theorem pairCount_eq_sum_multichoose (n j : ℕ) :
    pairCount α n j =
    ∑ s : Fin (j + 1), (Fintype.card α).choose s.val *
      ((Fintype.card α - s.val).multichoose (n-j) * s.val.multichoose (j-s.val)) := by
  have h := Nat.card_congr (Equiv.ofBijective (fromChoices (α := α) (n := n) (j := j))
    ⟨fromChoices_injective, fromChoices_surjective⟩)
  rw [Nat.card_eq_fintype_card] at h
  exact h.symm.trans (card_allChoices n j).symm

theorem pairCount_eq_sum_choose (n j : ℕ) :
    pairCount α n j =
    ∑ s : Fin (j + 1), (Fintype.card α).choose s.val *
      (((Fintype.card α - s.val) + (n-j) - 1).choose (n-j) *
        ((s.val + (j-s.val) - 1).choose (j-s.val))) := by
  simpa only [Nat.multichoose_eq] using pairCount_eq_sum_multichoose (α := α) n j

theorem sum_multichoose_le_pairCount (n j : ℕ) :
    (∑ s : Fin (j + 1), (Fintype.card α).choose s.val *
      ((Fintype.card α - s.val).multichoose (n-j) * s.val.multichoose (j-s.val))) ≤
      pairCount α n j :=
  (pairCount_eq_sum_multichoose n j).ge

theorem sum_choose_le_pairCount (n j : ℕ) :
    (∑ s : Fin (j + 1), (Fintype.card α).choose s.val *
      (((Fintype.card α - s.val) + (n-j) - 1).choose (n-j) *
        ((s.val + (j-s.val) - 1).choose (j-s.val)))) ≤ pairCount α n j := by
  simpa only [Nat.multichoose_eq] using sum_multichoose_le_pairCount (α := α) n j

#print axioms pairCount_eq_sum_choose
#print axioms sum_choose_le_pairCount

end RepeatedDenominatorPacking
