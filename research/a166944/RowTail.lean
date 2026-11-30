import FormalConjectures.OEIS.«166944»

/-! The affine tail and doubling-interval bound for OEIS A166944.

The recurrence, parity, growth, affine difference and doubling bound
are adapted from OeisA166944.conjecture.R2.lean.
-/

open OeisA166944
namespace RowTail


private theorem step {n : ℕ} (hn : 2 ≤ n) :
    a n = a (n - 1) + (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, Nat.add_sub_cancel]
  split <;> rfl

private theorem diff {n : ℕ} (hn : 2 ≤ n) : d n = (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
  unfold d
  rw [step hn, Nat.add_sub_cancel_left]

private theorem growth {n : ℕ} (hn : 2 ≤ n) : a (n - 1) + 1 ≤ a n := by
  by_cases h : n = 2
  · subst n; decide
  have hi : 0 < (if n % 2 = 0 then n else n - 2) := by split <;> omega
  rw [step hn]
  have := Nat.gcd_pos_of_pos_left (a (n - 1)) hi
  omega

private theorem offset_mono {n b : ℕ} (hb : 2 ≤ b) (h : b ≤ n) :
    a b + n ≤ a n + b := by
  induction n, h using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    have := growth (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    omega

private theorem parity {n : ℕ} (hn : 2 ≤ n) : a n % 2 = n % 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep := step (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have ho : (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2).gcd (a n) % 2 = 1 := by
      by_contra h
      have he : 2 ∣ (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2).gcd (a n) := Nat.dvd_of_mod_eq_zero (by omega)
      have h₁ := Nat.mod_eq_zero_of_dvd (he.trans (Nat.gcd_dvd_left ..))
      have h₂ := Nat.mod_eq_zero_of_dvd (he.trans (Nat.gcd_dvd_right ..))
      split at h₁ <;> omega
    omega

/-- The gcd divides the distance of the preceding value from three times
the gcd index. This bounds every term by the line of slope three. -/
private theorem upper (n : ℕ) : a n ≤ 3 * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hs : n < 3
    · interval_cases n <;> decide
    let i := if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2
    let g := i.gcd (a n)
    have hstep : a (n + 1) = a n + g := by simpa [g, i] using step (n := n + 1) (by omega)
    have hx : g ∣ 3 * i := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) 3
    have ha : g ∣ a n := Nat.gcd_dvd_right ..
    by_cases h : a n < 3 * i
    · have := Nat.le_of_dvd (by omega : 0 < 3 * i - a n) (Nat.dvd_sub hx ha)
      have hi : i ≤ n + 1 := by dsimp [i]; split <;> omega
      omega
    · have par := parity (n := n) (by omega)
      dsimp only [i] at hx h
      split at h <;> rename_i e
      · omega
      · rw [if_neg e] at hx
        have odd : 3 * (n + 1 - 2) < a n := by omega
        have := Nat.le_of_dvd (by omega : 0 < a n - 3 * (n + 1 - 2)) (Nat.dvd_sub ha hx)
        omega

private theorem affine_diff {n c : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c)
    (h : a (n - 1) = (n - 1) + c) :
    d n = if n % 2 = 0 then n.gcd (c - 1) else (n - 2).gcd (c + 1) := by
  rw [diff hn, h]
  split <;> rename_i he
  · rw [show n - 1 + c = (c - 1) + n by omega, Nat.gcd_add_self_right]
  · rw [show n - 1 + c = (c + 1) + (n - 2) by omega, Nat.gcd_add_self_right]

private theorem add_diff {n : ℕ} (hn : 2 ≤ n) : a n = a (n - 1) + d n := by
  have := growth hn
  unfold d
  omega

/-- In the doubling interval a gcd exceeding r would equal its index.
Parity excludes the even case. In the odd case the only possible quotient
of the preceding term by that index is three, again excluded by parity. -/
theorem early_bound {r n : ℕ} (hr : 7 ≤ r) (hs : a (r + 2) = 3 * r)
    (hlo : r + 2 < n) (hhi : n ≤ 2 * r) : d n ≤ r := by
  by_contra h
  have hd := diff (n := n) (by omega)
  have dv : d n ∣ (if n % 2 = 0 then n else n - 2) := hd ▸ Nat.gcd_dvd_left ..
  have da : d n ∣ a (n - 1) := hd ▸ Nat.gcd_dvd_right ..
  have par := parity (n := n - 1) (by omega)
  split at dv <;> rename_i e
  · have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega : n ≠ 0) dv (by omega)
    have two : 2 ∣ d n := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.mod_eq_zero_of_dvd (two.trans da)
    omega
  · have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega : n - 2 ≠ 0) dv (by omega)
    rw [← eq] at da
    obtain ⟨t, ht⟩ := da
    have lower := offset_mono (b := r + 2) (n := n - 1) (by omega) (by omega)
    rw [hs] at lower
    have up := upper (n - 1)
    have t₁ : 2 < t := by
      by_contra! ht'
      have := Nat.mul_le_mul_left (n - 2) ht'
      omega
    have t₂ : t < 4 := by
      by_contra! ht'
      have := Nat.mul_le_mul_left (n - 2) ht'
      omega
    rw [show t = 3 by omega] at ht
    omega

/-- A twin-prime offset remains fixed until either parity reaches a
nonzero multiple of its corresponding prime. -/
theorem tail {b c u : ℕ} (hb : 2 ≤ b) (hc : 4 ≤ c) (even : c % 2 = 0)
    (start : a b = b + c) (hu : u < 2 * (c - 1)) (hu' : u ≤ c + 2)
    (pr : (c - 1).Prime ∧ (c + 1).Prime) :
    ∀ n, b < n → n ≤ u → d n = 1 ∧ a n = n + c := by
  have next : ∀ n, b < n → n ≤ u → a (n - 1) = n - 1 + c → d n = 1 := by
    intro n hn he h
    rw [affine_diff (by omega) (by omega) h]
    split <;> rename_i e
    · apply Nat.Coprime.gcd_eq_one
      apply Nat.Coprime.symm
      apply pr.1.coprime_iff_not_dvd.mpr
      intro dv
      have := Nat.eq_of_dvd_of_lt_two_mul (by omega : n ≠ 0) dv (by omega)
      omega
    · apply Nat.Coprime.gcd_eq_one
      apply Nat.Coprime.symm
      apply pr.2.coprime_iff_not_dvd.mpr
      intro dv
      have := Nat.le_of_dvd (by omega : 0 < n - 2) dv
      omega
  have run : ∀ n, b ≤ n → n ≤ u → a n = n + c := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => start
    | succ n hn ih =>
      intro he
      have prev := ih (by omega)
      have hg := next (n + 1) (by omega) he (by simpa using prev)
      have ha := add_diff (n := n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ha
      omega
  exact fun n hn he => ⟨next n hn he (run _ (by omega) (by omega)), run n (by omega) he⟩

/-- The first nonunit increment after the start of the affine segment. -/
theorem locked {b c : ℕ} (hb : 2 ≤ b) (hc : 6 ≤ c) (even : c % 2 = 0)
    (start : a b = b + c) (room : b ≤ c + 2) (pr : (c - 1).Prime ∧ (c + 1).Prime) :
    d (c + 3) = c + 1 ∧ a (c + 3) = 3 * (c + 1) ∧
      ∀ n, b < n → n ≤ c + 2 → d n = 1 ∧ a n = n + c := by
  have run := tail hb (by omega) even start (u := c + 2) (by omega) le_rfl pr
  have last : a (c + 2) = c + 2 + c := by
    by_cases h : b = c + 2
    · rwa [h] at start
    · exact (run _ (by omega) le_rfl).2
  have hj := affine_diff (n := c + 3) (c := c) (by omega) (by omega) (by simpa using last)
  rw [if_neg (by omega)] at hj
  simp at hj
  have ha := add_diff (n := c + 3) (by omega)
  simp at ha
  exact ⟨hj, by omega, run⟩

end RowTail
