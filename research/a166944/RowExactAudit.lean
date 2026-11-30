import RowCertified
import OMAReductions.R_OeisA166944_conjecture_R2

/-! The exact finite restriction of hypothesis H2 from reduction R2. -/
open OeisA166944
namespace RowCertified

theorem finite_H2 : ∀ r : ℕ, 661 ≤ r → r < 1577311321124677111 → d (r+2)=r →
    let blocks := (r-2)/(2*(4*r+1).sqrt)
    (((Finset.Ioc (r+2) (2*r)).filter (fun n => 1 < d n)).filter
      (fun n => n%2 ≠ 0)).card ≤ blocks - 2*blocks/3 :=
  fun r hr hu hit => bounded r hr hu hit

#print axioms finite_H2
end RowCertified
