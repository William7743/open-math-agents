import Mathlib.FieldTheory.Finite.Basic

namespace DigitBlocks

/-- A change of one decimal digit at each of k positions spaced φ(m) apart
can shift an arbitrary starting residue to any prescribed residue modulo m. -/
theorem choose_flips (m a r : ℕ) (hm : 0 < m) (hc : Nat.Coprime 10 m) :
    ∃ k < m, a + ∑ i ∈ Finset.range k, 10 ^ ((i+1)*m.totient) ≡ r [MOD m] := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let delta : ZMod m := (r : ZMod m) - (a : ZMod m)
  refine ⟨delta.val, delta.val_lt, ?_⟩
  have hu : (10 : ZMod m) ^ m.totient = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc)
    simpa using h
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  have shift (i : ℕ) : (10 : ZMod m) ^ ((i+1)*m.totient) = 1 := by
    rw [Nat.mul_comm, pow_mul, hu, one_pow]
  simp only [shift, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    ZMod.natCast_zmod_val]
  dsimp [delta]
  abel

end DigitBlocks
#print axioms DigitBlocks.choose_flips
