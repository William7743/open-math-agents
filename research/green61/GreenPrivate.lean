import Mathlib

namespace GreenPrivate

/-- A finite sum cover can be thinned so that each retained element occurs in the unique
representation of some target. -/
theorem exists_irredundant_cover (I : Finset ℕ) (f : ℕ → ℕ) (B C : Finset ℕ)
    (hcover : ∀ i ∈ I, ∃ b ∈ B, ∃ c ∈ C, b + c = f i) :
    ∃ B' C' : Finset ℕ, B' ⊆ B ∧ C' ⊆ C ∧
      (∀ i ∈ I, ∃ b ∈ B', ∃ c ∈ C', b + c = f i) ∧
      (∀ b ∈ B', ∃ i ∈ I, ∃ c ∈ C', b + c = f i ∧
        ∀ x ∈ B', ∀ y ∈ C', x + y = f i → x = b ∧ y = c) ∧
      (∀ c ∈ C', ∃ i ∈ I, ∃ b ∈ B', b + c = f i ∧
        ∀ x ∈ B', ∀ y ∈ C', x + y = f i → x = b ∧ y = c) := by
  classical
  let Covers (P Q : Finset ℕ) := ∀ i ∈ I, ∃ b ∈ P, ∃ c ∈ Q, b + c = f i
  let Feasible (k : ℕ) :=
    ∃ P Q : Finset ℕ, P ⊆ B ∧ Q ⊆ C ∧ Covers P Q ∧ P.card + Q.card = k
  have hex : ∃ k, Feasible k := ⟨_, B, C, Finset.Subset.refl B, Finset.Subset.refl C, hcover, rfl⟩
  obtain ⟨P, Q, hPB, hQC, hPQ, hsize⟩ := Nat.find_spec hex
  have hminimal (S T : Finset ℕ) (hSB : S ⊆ B) (hTC : T ⊆ C) (hST : Covers S T) :
      P.card + Q.card ≤ S.card + T.card := by
    rw [hsize]
    exact Nat.find_min' hex (show Feasible _ from ⟨S, T, hSB, hTC, hST, rfl⟩)
  refine ⟨P, Q, hPB, hQC, hPQ, ?_, ?_⟩
  · intro b hb
    have hessential : ¬ Covers (P.erase b) Q := by
      intro he
      have hle := hminimal _ _ ((Finset.erase_subset b P).trans hPB) hQC he
      have hlt := Finset.card_erase_lt_of_mem hb
      omega
    obtain ⟨i, hi, hnone⟩ : ∃ i ∈ I, ¬ ∃ x ∈ P.erase b, ∃ y ∈ Q, x + y = f i := by
      by_contra! h
      exact hessential h
    have hleft (x : ℕ) (hx : x ∈ P) (y : ℕ) (hy : y ∈ Q) (hxy : x + y = f i) :
        x = b := by
      by_contra hxb
      exact hnone ⟨x, Finset.mem_erase.mpr ⟨hxb, hx⟩, y, hy, hxy⟩
    obtain ⟨x, hx, c, hc, hxc⟩ := hPQ i hi
    have hbc : b + c = f i := hleft x hx c hc hxc ▸ hxc
    refine ⟨i, hi, c, hc, hbc, ?_⟩
    intro u hu v hv huv
    have hub := hleft u hu v hv huv
    exact ⟨hub, by omega⟩
  · intro c hc
    have hessential : ¬ Covers P (Q.erase c) := by
      intro he
      have hle := hminimal _ _ hPB ((Finset.erase_subset c Q).trans hQC) he
      have hlt := Finset.card_erase_lt_of_mem hc
      omega
    obtain ⟨i, hi, hnone⟩ : ∃ i ∈ I, ¬ ∃ x ∈ P, ∃ y ∈ Q.erase c, x + y = f i := by
      by_contra! h
      exact hessential h
    have hright (x : ℕ) (hx : x ∈ P) (y : ℕ) (hy : y ∈ Q) (hxy : x + y = f i) :
        y = c := by
      by_contra hyc
      exact hnone ⟨x, hx, y, Finset.mem_erase.mpr ⟨hyc, hy⟩, hxy⟩
    obtain ⟨b, hb, y, hy, hby⟩ := hPQ i hi
    have hbc : b + c = f i := hright b hb y hy hby ▸ hby
    refine ⟨i, hi, b, hb, hbc, ?_⟩
    intro u hu v hv huv
    have hvc := hright u hu v hv huv
    exact ⟨by omega, hvc⟩

end GreenPrivate

#print axioms GreenPrivate.exists_irredundant_cover
