import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace A352148

/-- Adding a multiple of ten times the square preserves and reflects every
decimal congruence. The second factor of the difference is a unit modulo ten. -/
theorem shifted_quadratic_modEq {k : ℕ} (hk : 0 < k) (w x y : ℕ) :
    x + 10^k*x^2 ≡ y + 10^k*y^2 [MOD 10^w] ↔ x ≡ y [MOD 10^w] := by
  let Q := 10^k
  let c := 1 + Q*(x+y)
  have hd : 10 ∣ Q := dvd_pow_self _ (by omega)
  have hc0 : c % 10 = 1 := by
    dsimp [c]
    rw [Nat.add_mod, Nat.mul_mod Q, Nat.mod_eq_zero_of_dvd hd]
    simp
  have hc : Nat.Coprime 10 c := by
    change Nat.gcd 10 c = 1
    rw [Nat.gcd_rec, hc0]
    decide
  constructor
  · intro h
    apply Nat.ModEq.cancel_right_of_coprime (hc.pow_left w).gcd_eq_one
    have eqx : x*c = (x+Q*x^2)+Q*x*y := by dsimp [c]; ring
    have eqy : y*c = (y+Q*y^2)+Q*x*y := by dsimp [c]; ring
    rw [eqx,eqy]
    exact h.add_right _
  · intro h
    exact h.add ((h.pow 2).mul_left _)

/-- The shifted quadratic permutes residue classes modulo each power of ten. -/
theorem shifted_quadratic_bijective {k : ℕ} (hk : 0 < k) (w : ℕ) :
    Function.Bijective (fun t : Fin (10^w) =>
      (⟨(t.val+10^k*t.val^2)%(10^w), Nat.mod_lt _ (by positivity)⟩ : Fin (10^w))) := by
  apply Finite.injective_iff_bijective.mp
  intro x y hxy
  have h := (shifted_quadratic_modEq hk w x.val y.val).1 (congrArg Fin.val hxy)
  apply Fin.ext
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using h

end A352148
