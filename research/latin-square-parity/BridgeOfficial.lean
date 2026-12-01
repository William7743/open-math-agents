import AlonTarsiOrders.Janssen
import OMAReductions.R_opg_even_vs_odd_latin_squares_R1_H3_R1
import SignedSum

namespace LatinBridge
open OMA.S_opg_even_vs_odd_latin_squares
open OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1

noncomputable def toOMA (n : ℕ) :
    {L : Fin n → Fin n → Fin n // _root_.LatinSquare.IsLatin L} ≃ LatinSquare n where
  toFun L := ⟨L.1, L.2.row_bij rfl, L.2.col_bij rfl⟩
  invFun L := ⟨L.1, fun i => (L.2.1 i).injective, fun j => (L.2.2 j).injective⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem signed_eq (n : ℕ) : AlonTarsiOrders.alonTarsiEvenOdd n =
    (Nat.card {L : LatinSquare n // sign L = 1} : ℤ) -
      (Nat.card {L : LatinSquare n // sign L = -1} : ℤ) := by
  classical
  let : Fintype (LatinSquare n) := Fintype.ofEquiv _ (toOMA n)
  rw [← signed_sum_eq_difference (@sign n)]
  unfold AlonTarsiOrders.alonTarsiEvenOdd
  apply Fintype.sum_equiv (toOMA n)
  intro L
  simp [sign, toOMA, DeterminantFormula.rowPerm, AlonTarsiOrders.colPerm, Units.coe_prod]
  rfl

theorem reduced_of_external (m : ℕ) (he : Even (m+1))
    (hne : AlonTarsiOrders.alonTarsiEvenOdd (m+1) ≠ 0) :
    let R := {L : LatinSquare (m+1) // (∀ j, L.val 0 j = j) ∧ ∀ i, L.val i 0 = i}
    Nat.card {L : R // sign L.val = 1} ≠ Nat.card {L : R // sign L.val = -1} := by
  dsimp only
  intro hred
  have h := card_all_eq_of_card_reduced_eq he hred
  exact hne (by rw [signed_eq, h, sub_self])

theorem reduced_26 :
    let R := {L : LatinSquare 26 // (∀ j, L.val 0 j = j) ∧ ∀ i, L.val i 0 = i}
    Nat.card {L : R // sign L.val = 1} ≠ Nat.card {L : R // sign L.val = -1} :=
  reduced_of_external 25 (by decide) AlonTarsiOrders.alonTarsiEvenOdd_26_ne_zero

#print axioms reduced_26
end LatinBridge


