import Mathlib

namespace OMA.Stationary

/-- Composing the transition maps gives a quotient map to any earlier stage. -/
private lemma towerCover {T : ℕ → FiniteGrp.{0}}
    (step : ∀ k, ∃ q : T (k + 1) →* T k, Function.Surjective q)
    {k m : ℕ} (hkm : k ≤ m) :
    ∃ q : T m →* T k, Function.Surjective q := by
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨MonoidHom.id _, Function.surjective_id⟩
  | succ n _ ih =>
    obtain ⟨f, hf⟩ := step n
    obtain ⟨g, hg⟩ := ih
    exact ⟨g.comp f, hg.comp hf⟩

/-- A stage of maximum order in a bounded finite quotient tower covers every stage. -/
theorem exists_common_cover (T : ℕ → FiniteGrp.{0})
    (step : ∀ k, ∃ q : T (k + 1) →* T k, Function.Surjective q)
    (bounded : ∃ B : ℕ, ∀ k, Nat.card (T k) ≤ B) :
    ∃ K : ℕ, ∀ k, ∃ q : T K →* T k, Function.Surjective q := by
  let order (k : ℕ) : ℕ := Nat.card (T k)
  have bdd : BddAbove (Set.range order) := by
    obtain ⟨B, hB⟩ := bounded
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hB k
  obtain ⟨n, ⟨K, hK⟩, greatest⟩ :=
    bdd.exists_isGreatest_of_nonempty (Set.range_nonempty order)
  subst n
  refine ⟨K, fun k => ?_⟩
  rcases le_total k K with h | h
  · exact towerCover step h
  · obtain ⟨q, hq⟩ := towerCover step h
    have hbij : Function.Bijective q :=
      hq.bijective_of_nat_card_le (greatest (Set.mem_range_self k))
    let e : T k ≃* T K := MulEquiv.ofBijective q hbij
    exact ⟨e.symm.toMonoidHom, e.symm.surjective⟩

end OMA.Stationary

#print axioms OMA.Stationary.exists_common_cover
