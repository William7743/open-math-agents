import Digits
import Certificate

/-! Kernel-checked simultaneous witnesses for the first 128 representation counts. -/

namespace PolygonalDigits
open OeisA160324 Round18 CountCertificate

theorem small_coverage {q : ℕ} (hq : 0 < q) (hmax : q ≤ 128) :
    ∃ n : ℕ, a n = q := by
  let i : Fin 128 := ⟨q-1,by omega⟩
  obtain ⟨hi,hd⟩ := checked_digits i
  have eqn := read_count 8 (witness i) hi
  simp only [encode_eq_sum] at hd
  simp only [show (2:ℕ)^8 = 256 by decide, OeisA160324.pentagonal,
    OeisA160324.hexagonal, OeisA160324.polygonalNumber,
    show (5:ℕ)-2 = 3 by decide, show (6:ℕ)-2 = 4 by decide] at eqn
  refine ⟨witness i,eqn.symm.trans ?_⟩
  rw [hd]
  dsimp [i]
  omega

end PolygonalDigits

#print axioms PolygonalDigits.small_coverage

