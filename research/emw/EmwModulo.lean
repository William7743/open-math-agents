import Mathlib.NumberTheory.Pell
import Mathlib.Tactic

namespace EmwLift

theorem dvd_y_of_fundamental {d m : ℤ} {a : Pell.Solution₁ d}
    (ha : Pell.IsFundamental a) (hy : m ∣ a.y) (b : Pell.Solution₁ d) :
    m ∣ b.y := by
  have pow_dvd (n : ℕ) : m ∣ (a ^ n).y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Pell.Solution₁.y_mul]
      exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_left ih _)
  have zpow_dvd (n : ℤ) : m ∣ (a ^ n).y := by
    cases n with
    | ofNat n => simpa using pow_dvd n
    | negSucc n => simpa [zpow_negSucc, Pell.Solution₁.y_inv] using pow_dvd (n + 1)
  obtain ⟨n, hn | hn⟩ := ha.eq_zpow_or_neg_zpow b
  · rw [hn]
    exact zpow_dvd n
  · rw [hn, Pell.Solution₁.y_neg]
    exact dvd_neg.mpr (zpow_dvd n)

theorem not_dvd_y_of_nat_solution {d x y : ℕ}
    (h : x * x = 1 + d * y * y) (hy : ¬ d ∣ y)
    {a : Pell.Solution₁ (d : ℤ)} (ha : Pell.IsFundamental a) :
    ¬ (d : ℤ) ∣ a.y := by
  intro had
  have hz : (x : ℤ) * x = 1 + (d : ℤ) * y * y := by exact_mod_cast h
  have heq : (x : ℤ) ^ 2 - (d : ℤ) * (y : ℤ) ^ 2 = 1 := by
    rw [pow_two, pow_two, ← mul_assoc, hz]
    ring
  have hd := dvd_y_of_fundamental ha had (Pell.Solution₁.mk x y heq)
  rw [Pell.Solution₁.y_mk] at hd
  exact hy (by exact_mod_cast hd)

theorem dvd_coord_of_fundamental {d m : ℤ} {a : Pell.Solution₁ d}
    (ha : Pell.IsFundamental a) (hx : m ∣ a.x) (b : Pell.Solution₁ d) :
    m ∣ b.x ∨ m ∣ b.y := by
  have pow_dvd (n : ℕ) : m ∣ (a ^ n).x ∨ m ∣ (a ^ n).y := by
    induction n with
    | zero => exact Or.inr (by simp)
    | succ n ih =>
      rw [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
      rcases ih with ih | ih
      · exact Or.inr (dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hx _))
      · exact Or.inl (dvd_add (dvd_mul_of_dvd_right hx _)
          (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ih _) _))
  have zpow_dvd (n : ℤ) : m ∣ (a ^ n).x ∨ m ∣ (a ^ n).y := by
    cases n with
    | ofNat n => simpa using pow_dvd n
    | negSucc n =>
      simpa [zpow_negSucc, Pell.Solution₁.x_inv, Pell.Solution₁.y_inv] using pow_dvd (n+1)
  obtain ⟨n, hn | hn⟩ := ha.eq_zpow_or_neg_zpow b
  · rw [hn]
    exact zpow_dvd n
  · simpa [hn, Pell.Solution₁.x_neg, Pell.Solution₁.y_neg] using zpow_dvd n

theorem not_sq_dvd_x_of_five {d : ℤ}
    (hd : d % 5 = 4 ∨ d % 5 = 1)
    {a : Pell.Solution₁ d} (ha : Pell.IsFundamental a)
    (b : Pell.Solution₁ d) (h5 : (5 : ℤ) ∣ b.x) (h25 : ¬ (25 : ℤ) ∣ b.x) :
    (5 : ℤ) ∣ a.x ∧ ¬ (25 : ℤ) ∣ a.x := by
  have modEq (s : Pell.Solution₁ d) :
      (s.x % 5 * (s.x % 5) - d % 5 * (s.y % 5 * (s.y % 5))) % 5 = 1 := by
    have h := congrArg (fun t : ℤ => t % 5) s.prop
    rw [pow_two, pow_two] at h
    change _ = (1 : ℤ) at h
    simpa only [Int.sub_emod, Int.mul_emod, Int.emod_emod] using h
  have hby : ¬ (5 : ℤ) ∣ b.y := by
    intro hy
    have h := modEq b
    rw [Int.emod_eq_zero_of_dvd h5, Int.emod_eq_zero_of_dvd hy] at h
    simp at h
  have hay : ¬ (5 : ℤ) ∣ a.y := fun h => hby (dvd_y_of_fundamental ha h b)
  have hax : (5 : ℤ) ∣ a.x := by
    rw [Int.dvd_iff_emod_eq_zero] at hay ⊢
    have h := modEq a
    have hxp := Int.emod_nonneg a.x (by decide : (5 : ℤ) ≠ 0)
    have hxu := Int.emod_lt_of_pos a.x (by decide : (0 : ℤ) < 5)
    have hyp := Int.emod_nonneg a.y (by decide : (5 : ℤ) ≠ 0)
    have hyu := Int.emod_lt_of_pos a.y (by decide : (0 : ℤ) < 5)
    revert h hay
    generalize a.x % 5 = u at hxp hxu ⊢
    generalize a.y % 5 = v at hyp hyu ⊢
    rcases hd with hd | hd <;> rw [hd] <;> interval_cases u <;> interval_cases v <;> decide
  refine ⟨hax, fun h => ?_⟩
  rcases dvd_coord_of_fundamental ha h b with hbx | hy
  · exact h25 hbx
  · exact hby (dvd_trans (by decide : (5 : ℤ) ∣ 25) hy)
/-- A residue witnessed by any point of the Pell equation suffices to
exclude a powerful fundamental center at a split prime of order four. -/
theorem fails_powerful_of_witness {d : ℕ} (hd : (d:ℤ)%5=4 ∨ (d:ℤ)%5=1)
    (witness : ∃ X Y : ℕ, X^2 = 1+d*Y^2 ∧ 5 ∣ X ∧ ¬ 25 ∣ X)
    {a : Pell.Solution₁ (d:ℤ)} (ha : Pell.IsFundamental a) :
    ¬ (∀ p ∈ a.x.toNat.primeFactors, p^2 ∣ a.x.toNat) := by
  obtain ⟨X, Y, he, h5, h25⟩ := witness
  have he' : (X:ℤ)^2 = 1+(d:ℤ)*(Y:ℤ)^2 := by exact_mod_cast he
  let b := Pell.Solution₁.mk (d := (d:ℤ)) X Y (by linarith)
  have hb : (5:ℤ) ∣ b.x := by change (5:ℤ) ∣ (X:ℤ); exact_mod_cast h5
  have hb' : ¬ (25:ℤ) ∣ b.x := by change ¬ (25:ℤ) ∣ (X:ℤ); exact_mod_cast h25
  obtain ⟨hax, hax'⟩ := not_sq_dvd_x_of_five hd ha b hb hb'
  have ax : (a.x.toNat:ℤ) = a.x := Int.toNat_of_nonneg ha.x_pos.le
  rw [← ax] at hax hax'
  intro hp
  have h := hp 5 (Nat.mem_primeFactors.mpr ⟨by decide, by exact_mod_cast hax,
    by have := ha.x_pos; omega⟩)
  exact hax' (by exact_mod_cast (show 25 ∣ a.x.toNat from h))

#print axioms fails_powerful_of_witness
end EmwLift
