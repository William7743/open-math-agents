import Mathlib

namespace GridArithmetic

theorem exists_grid_cell_of_ge {J n : ℕ} (hJ : 10000 ≤ J)
    (hn : 10000 * J ^ 2 ≤ n) :
    ∃ j i : ℕ, j = n.sqrt / 100 ∧ J ≤ j ∧ i < 20001 ∧
      let a := 10000 * j ^ 2 + i * j
      a ≤ n ∧ n ≤ a + j := by
  let j := n.sqrt / 100
  have hdiv : 100 * j ≤ n.sqrt := Nat.mul_div_le _ _
  have hdiv' : n.sqrt < 100 * (j + 1) := by omega
  have hsq : n.sqrt * n.sqrt ≤ n := Nat.sqrt_le n
  have hsq' : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
  have hJj : J ≤ j := by
    by_contra! h
    have hs : n.sqrt + 1 ≤ 100 * J := by omega
    have hmul := Nat.mul_self_le_mul_self hs
    nlinarith only [hn, hsq', hmul]
  have hlo : 10000 * j ^ 2 ≤ n := by
    have hmul := Nat.mul_self_le_mul_self hdiv
    nlinarith only [hsq, hmul]
  have hhi : n < 10000 * j ^ 2 + 20001 * j := by
    have hs : n.sqrt + 1 ≤ 100 * (j + 1) := hdiv'
    have hmul := Nat.mul_self_le_mul_self hs
    have hj : 10000 ≤ j := hJ.trans hJj
    nlinarith only [hsq', hmul, hj]
  let d := n - 10000 * j ^ 2
  let i := d / j
  have hj : 0 < j := by omega
  have hi : i < 20001 := by
    apply (Nat.div_lt_iff_lt_mul hj).2
    omega
  have hbase : 10000 * j ^ 2 + d = n := by omega
  have hil : i * j ≤ d := Nat.div_mul_le_self _ _
  have hiu : d < i * j + j := by
    have hmod := Nat.mod_lt d hj
    have hdecomp := Nat.mod_add_div d j
    rw [Nat.mul_comm j] at hdecomp
    change d % j + i * j = d at hdecomp
    omega
  exact ⟨j, i, rfl, hJj, hi, by omega, by omega⟩

theorem exists_grid_cell {n : ℕ} (hn : 10000 * 250000 ^ 2 ≤ n) :
    ∃ j i : ℕ, j = n.sqrt / 100 ∧ 250000 ≤ j ∧ i < 20001 ∧
      let a := 10000 * j ^ 2 + i * j
      a ≤ n ∧ n ≤ a + j :=
  exists_grid_cell_of_ge (by decide) hn

end GridArithmetic

#print axioms GridArithmetic.exists_grid_cell_of_ge
#print axioms GridArithmetic.exists_grid_cell
