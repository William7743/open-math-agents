import Box

/-! # Unbounded representation counts in represented residue classes -/

namespace OMA.LargeClass

open OeisA160324

/-- The triples of natural numbers with every coordinate below `B`. -/
def cube (B : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range B ×ˢ (Finset.range B ×ˢ Finset.range B)

/-- A function into the naturals with quadratic growth on three-dimensional
boxes has fibers containing arbitrarily many distinct triples. -/
theorem exists_large_cube_fiber (f : ℕ × ℕ × ℕ → ℕ) (C K : ℕ)
    (h : ∀ B ≥ 1, ∀ p ∈ cube B, f p ≤ C * B ^ 2) :
    ∃ (n : ℕ) (s : Finset (ℕ × ℕ × ℕ)), K < s.card ∧ ∀ p ∈ s, f p = n := by
  let B := K * (C + 1) + 1
  have hB : 1 ≤ B := by dsimp [B]; omega
  have hBsq : 1 ≤ B ^ 2 := by
    have : 0 < B := hB
    exact Nat.succ_le_of_lt (pow_pos this _)
  let t := Finset.range (C * B ^ 2 + 1)
  have hm : ∀ p ∈ cube B, f p ∈ t := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h B hB p hp))
  have hsize : t.card * K < (cube B).card := by
    simp only [t, cube, Finset.card_range, Finset.card_product]
    calc
      (C * B ^ 2 + 1) * K ≤ (C * B ^ 2 + B ^ 2) * K :=
        Nat.mul_le_mul_right K (Nat.add_le_add_left hBsq _)
      _ = (K * (C + 1)) * B ^ 2 := by ring
      _ < B * B ^ 2 := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by omega)
      _ = B * (B * B) := by ring
  obtain ⟨n, _, hn⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hm hsize
  exact ⟨n, (cube B).filter (fun p => f p = n), hn,
    fun p hp => (Finset.mem_filter.mp hp).2⟩

private def value (p : ℕ × ℕ × ℕ) : ℕ :=
  p.1 ^ 2 + OeisA160324.pentagonal p.2.1 + hexagonal p.2.2

private theorem card_le_a (n : ℕ) (s : Finset (ℕ × ℕ × ℕ))
    (h : ∀ p ∈ s, value p = n) : s.card ≤ a n := by
  have heq : ((cube (n.sqrt + 2)).filter (fun p => value p = n)).card = a n := by
    rw [Finset.card_filter]
    simp only [cube, Finset.sum_product, a, value]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    refine Finset.sum_congr rfl (fun y _ => ?_)
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases he : x ^ 2 + OeisA160324.pentagonal y + hexagonal z = n <;> simp [he]
  rw [← heq]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hx, hy, hz⟩ := OMA.Box.representation_bounds (h p hp)
  simp [cube, hx, hy, hz, h p hp]

private theorem shift_mod (m x i : ℕ) : x + (2 * m) * i ≡ x [MOD m] :=
  (Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl x)).of_dvd
    (show m ∣ 2 * m from ⟨2, by ring⟩)

private theorem polygonal_mod (k m x i : ℕ) :
    polygonalNumber k (x + (2 * m) * i) ≡ polygonalNumber k x [MOD m] := by
  have hs (q : ℕ) : q + (2 * m) * i ≡ q [MOD 2 * m] :=
    Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl q)
  have hp : (x + (2 * m) * i) * (x + (2 * m) * i - 1) ≡ x * (x - 1) [MOD 2 * m] := by
    cases x with
    | zero => simpa using (hs 0).mul (Nat.ModEq.refl (0 + (2 * m) * i - 1))
    | succ x =>
      rw [show (x.succ + (2 * m) * i - 1) = x + (2 * m) * i by omega, Nat.succ_sub_one]
      exact (hs x.succ).mul (hs x)
  have hd : (x + (2 * m) * i) * (x + (2 * m) * i - 1) / 2 ≡ x * (x - 1) / 2 [MOD m] := by
    change _ % (2 * m) = _ % (2 * m) at hp
    change _ % m = _ % m
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, hp]
  exact (hd.mul_left (k - 2)).add (shift_mod m x i)

private theorem polygonal_le (k x : ℕ) :
    polygonalNumber k x ≤ ((k - 2) + 1) * x ^ 2 := by
  have hp : x * (x - 1) / 2 ≤ x ^ 2 := by
    exact (Nat.div_le_self _ _).trans (by rw [pow_two]; exact Nat.mul_le_mul_left _ (Nat.sub_le ..))
  unfold polygonalNumber
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.le_self_pow (by decide) x)

/-- Every residue class containing a represented value has unbounded
representation counts. -/
theorem exists_large_in_residue {m : ℕ} (hm : 0 < m) (x₀ y₀ z₀ K : ℕ) :
    ∃ n, n ≡ x₀ ^ 2 + OeisA160324.pentagonal y₀ + hexagonal z₀ [MOD m] ∧ K < a n := by
  let e : (ℕ × ℕ × ℕ) ↪ (ℕ × ℕ × ℕ) :=
    ⟨fun p => (x₀ + (2 * m) * p.1, y₀ + (2 * m) * p.2.1, z₀ + (2 * m) * p.2.2), by
      rintro ⟨p₁, p₂, p₃⟩ ⟨q₁, q₂, q₃⟩ h
      have hpos : 0 < 2 * m := Nat.mul_pos (by decide) hm
      simp only [Prod.mk.injEq, Nat.add_left_cancel_iff, Nat.mul_left_cancel_iff hpos] at h ⊢
      exact h⟩
  let D := x₀ + y₀ + z₀ + 2 * m
  have hgrowth (B : ℕ) (hB : 1 ≤ B) (p : ℕ × ℕ × ℕ) (hp : p ∈ cube B) :
      value (e p) ≤ (10 * D ^ 2) * B ^ 2 := by
    simp only [cube, Finset.mem_product, Finset.mem_range] at hp
    have coord_le (q i : ℕ) (hq : q + 2 * m ≤ D) (hi : i < B) :
        q + (2 * m) * i ≤ D * B := by
      calc
        _ ≤ q * B + (2 * m) * B := Nat.add_le_add
          (by simpa using Nat.mul_le_mul_left q hB)
          (Nat.mul_le_mul_left _ (Nat.le_of_lt hi))
        _ = (q + 2 * m) * B := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hq
    have hx := Nat.pow_le_pow_left (coord_le x₀ p.1 (by dsimp [D]; omega) hp.1) 2
    have hy := Nat.pow_le_pow_left (coord_le y₀ p.2.1 (by dsimp [D]; omega) hp.2.1) 2
    have hz := Nat.pow_le_pow_left (coord_le z₀ p.2.2 (by dsimp [D]; omega) hp.2.2) 2
    change (x₀ + (2 * m) * p.1) ^ 2 + polygonalNumber 5 (y₀ + (2 * m) * p.2.1) +
      polygonalNumber 6 (z₀ + (2 * m) * p.2.2) ≤ _
    calc
      _ ≤ (D * B) ^ 2 + 4 * (D * B) ^ 2 + 5 * (D * B) ^ 2 :=
        Nat.add_le_add (Nat.add_le_add hx ((polygonal_le 5 _).trans (Nat.mul_le_mul_left 4 hy)))
          ((polygonal_le 6 _).trans (Nat.mul_le_mul_left 5 hz))
      _ = _ := by ring
  obtain ⟨n, s, hcard, hs⟩ := exists_large_cube_fiber (fun p => value (e p)) (10 * D ^ 2) K hgrowth
  have hc : (s.map e).card ≤ a n := by
    apply card_le_a
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact hs q hq
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  refine ⟨n, ?_, hcard.trans_le (by simpa only [Finset.card_map] using hc)⟩
  rw [← hs p hp]
  exact (((shift_mod m x₀ p.1).pow 2).add (polygonal_mod 5 m y₀ p.2.1)).add
    (polygonal_mod 6 m z₀ p.2.2)

end OMA.LargeClass

#print axioms OMA.LargeClass.exists_large_cube_fiber
#print axioms OMA.LargeClass.exists_large_in_residue
