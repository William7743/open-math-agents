import FormalConjectures.Arxiv.«2110.04263».MultiplicativePersistence

/-!
# The five-step bound is attained
A witness for the sparse-multiple-of-five lemma in the R2 reduction.
-/

open Arxiv.«2110.04263»

theorem exact_five :
    5 ∣ 33575 ∧ ((Nat.digits 10 33575).filter (· != 1)).length ≤ 33 ∧
    (digitProduct^[1]) 33575 = 1575 ∧
    (digitProduct^[2]) 33575 = 175 ∧
    (digitProduct^[3]) 33575 = 35 ∧
    (digitProduct^[4]) 33575 = 15 ∧
    (digitProduct^[5]) 33575 = 5 := by
  decide +kernel

