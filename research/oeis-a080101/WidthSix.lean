import ShortGap
import NearbySmooth

namespace OeisA80101

private theorem primePow_eq_pow_of_prime_dvd {p x : ℕ} (hp : p.Prime)
    (hd : p ∣ x) (hx : IsPrimePow x) : ∃ k : ℕ, p ^ k = x := by
  obtain ⟨b, k, hb, _, rfl⟩ := (isPrimePow_nat_iff x).mp hx
  have : p = b := (Nat.prime_dvd_prime_iff_eq hp hb).mp (hp.dvd_of_dvd_pow hd)
  exact ⟨k, by rw [this]⟩

private theorem eight_dvd_pow_two_of_nine_lt {k : ℕ} (hk : 9 < (2 : ℕ) ^ k) :
    8 ∣ (2 : ℕ) ^ k := by
  have hge : 3 ≤ k := by
    by_contra! hlt
    have hle : (2 : ℕ) ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hle
    omega
  change (2 : ℕ) ^ 3 ∣ 2 ^ k
  exact pow_dvd_pow 2 hge

/-- Bounding the prime-power count in a width-six interval with a prime left endpoint. -/
theorem card_primePow_le_two_of_width_six_of_smooth
    (smooth : ∀ a b : ℕ, 9 < (2 : ℕ) ^ a → 9 < (3 : ℕ) ^ b →
      (2 : ℕ) ^ a ≤ (3 : ℕ) ^ b + 4 → (3 : ℕ) ^ b ≤ (2 : ℕ) ^ a + 4 → False)
    {p q : ℕ} (hp : p.Prime) (hp9 : 9 < p) (hq : q ≤ p + 6) :
    ((Finset.Ioo p q).filter IsPrimePow).card ≤ 2 := by
  by_cases hs : q ≤ p + 4
  · exact card_primePow_le_two_of_odd_short_interval (by omega)
      (hp.eq_two_or_odd.resolve_left (by omega)) hs
  let s := (Finset.Ioo p q).filter IsPrimePow
  change s.card ≤ 2
  have oddp := hp.eq_two_or_odd.resolve_left (by omega)
  have range_and_pow {x : ℕ} (hx : x ∈ s) : p < x ∧ x ≤ p + 5 ∧ IsPrimePow x := by
    obtain ⟨bounds, hpow⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp bounds
    exact ⟨hlo, by omega, hpow⟩
  have bound {a b : ℕ} (h : ∀ x ∈ s, x = a ∨ x = b) : s.card ≤ 2 := by
    apply le_trans (Finset.card_le_card (t := {a, b}) ?_) Finset.card_le_two
    intro x hx
    simpa using h x hx
  by_cases heven : ∃ e ∈ s, 2 ∣ e
  · obtain ⟨e, he, hde⟩ := heven
    obtain ⟨elo, ehi, hepow⟩ := range_and_pow he
    obtain ⟨a, ha⟩ := primePow_eq_pow_of_prime_dvd Nat.prime_two hde hepow
    have e8 : 8 ∣ e := ha ▸ eight_dvd_pow_two_of_nine_lt (by omega)
    have hp3 : ¬ 3 ∣ p := fun h =>
      (show 3 ≠ p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h)
    obtain ⟨bad, good, hbad, hpair⟩ : ∃ bad good : ℕ, 3 ∣ bad ∧
        (∀ x : ℕ, x = p + 2 ∨ x = p + 4 → x = bad ∨ x = good) := by
      have hmod : p % 3 ≠ 0 := fun h => hp3 (Nat.dvd_of_mod_eq_zero h)
      have hdiv := Nat.mod_add_div p 3
      by_cases h : p % 3 = 1
      · exact ⟨p + 2, p + 4, ⟨p / 3 + 1, by omega⟩, fun _ hx => hx⟩
      · exact ⟨p + 4, p + 2, ⟨p / 3 + 2, by omega⟩, fun _ hx => hx.symm⟩
    have bad_not_mem : bad ∉ s := by
      intro hmem
      obtain ⟨blo, bhi, hbpow⟩ := range_and_pow hmem
      obtain ⟨b, hb⟩ := primePow_eq_pow_of_prime_dvd Nat.prime_three hbad hbpow
      exact smooth a b (by omega) (by omega) (by omega) (by omega)
    apply bound (a := e) (b := good)
    intro x hx
    obtain ⟨xlo, xhi, hxpow⟩ := range_and_pow hx
    by_cases hdx : 2 ∣ x
    · obtain ⟨k, hk⟩ := primePow_eq_pow_of_prime_dvd Nat.prime_two hdx hxpow
      have x8 : 8 ∣ x := hk ▸ eight_dvd_pow_two_of_nine_lt (by omega)
      exact Or.inl (by omega)
    · obtain rfl | hgood := hpair x (by omega)
      · exact (bad_not_mem hx).elim
      · exact Or.inr hgood
  · apply bound (a := p + 2) (b := p + 4)
    intro x hx
    obtain ⟨xlo, xhi, _⟩ := range_and_pow hx
    have : ¬ 2 ∣ x := fun h => heven ⟨x, hx, h⟩
    omega

theorem card_primePow_le_two_of_width_six {p q : ℕ}
    (hp : p.Prime) (hp9 : 9 < p) (hq : q ≤ p + 6) :
    ((Finset.Ioo p q).filter IsPrimePow).card ≤ 2 :=
  card_primePow_le_two_of_width_six_of_smooth
    (fun _ _ => twoPow_threePow_not_close) hp hp9 hq

theorem card_primePow_le_two_of_width_six_gap {i : ℕ} (hi : 10 ≤ i)
    (hgap : Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime i + 6) :
    ((Finset.Ioo (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime (i + 1))).filter
      IsPrimePow).card ≤ 2 := by
  have hInf := Nat.infinite_setOfPred_prime
  have hlo : i ≤ Nat.nth Nat.Prime i := (Nat.nth_strictMono hInf).id_le i
  exact card_primePow_le_two_of_width_six (Nat.nth_mem_of_infinite hInf i) (by omega) hgap

end OeisA80101

#print axioms OeisA80101.card_primePow_le_two_of_width_six
#print axioms OeisA80101.card_primePow_le_two_of_width_six_gap
