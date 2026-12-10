import OMAStatements.S_oeis_a068192

namespace OMA.S_oeis_a068192

-- The previous-prime bounds and Bertrand argument are adapted from
-- reductions/oeis-a068192.R1.lean (credit: @perturbedmuffin).
private lemma prevPrime_bdd (x : ℕ) : BddAbove {p : ℕ | p < x ∧ Nat.Prime p} := by
  refine ⟨x, ?_⟩
  intro p hp
  exact (show p < x from hp.1).le

private lemma prevPrime_bounds {x : ℕ} (hx : 3 ≤ x) :
    prevPrime x < x ∧ (prevPrime x).Prime := by
  have hne : {p : ℕ | p < x ∧ Nat.Prime p}.Nonempty :=
    ⟨2, by omega, Nat.prime_two⟩
  exact Nat.sSup_mem hne (prevPrime_bdd x)

private lemma two_le_prod {n : ℕ} (hn : 0 < n) (hpos : ∀ j < n, 0 < aSeq j) :
    2 ≤ ∏ j : Fin n, aSeq j.1 := by
  have hPpos : 0 < ∏ j : Fin n, aSeq j.1 :=
    Finset.prod_pos fun j _ => hpos j.1 j.2
  let j : Fin n := ⟨0, hn⟩
  have hdvd : 2 ∣ ∏ j : Fin n, aSeq j.1 := by
    have hd := Finset.dvd_prod_of_mem (fun j : Fin n => aSeq j.1) (Finset.mem_univ j)
    simpa only [j, aSeq] using hd
  exact Nat.le_of_dvd hPpos hdvd

theorem two_le_aSeq (n : ℕ) : 2 ≤ aSeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [aSeq]
    | succ m =>
      let P := ∏ j : Fin (m + 1), aSeq j.1
      have hP : 2 ≤ P := two_le_prod (Nat.zero_lt_succ m) fun j hj => by
        have := ih j hj
        omega
      have hq := (prevPrime_bounds (x := 4 * P - 1) (by omega)).1
      rw [aSeq]
      change 2 ≤ 4 * P - prevPrime (4 * P - 1)
      omega

theorem aSeq_coprime_prod (n : ℕ) : Nat.Coprime (aSeq n) (∏ j : Fin n, aSeq j.1) := by
  cases n with
  | zero => simp
  | succ m =>
    let P := ∏ j : Fin (m + 1), aSeq j.1
    let q := prevPrime (4 * P - 1)
    have hP : 2 ≤ P := two_le_prod (Nat.zero_lt_succ m) fun j _ => by
      have := two_le_aSeq j
      omega
    have ⟨hql, hqp⟩ : q < 4 * P - 1 ∧ q.Prime := prevPrime_bounds (by omega)
    obtain ⟨s, hsp, hsl, hsu⟩ := Nat.bertrand (2 * P - 1) (by omega)
    have hsq : s ≤ q := le_csSup (prevPrime_bdd _) ⟨by omega, hsp⟩
    rw [aSeq]
    change Nat.Coprime (4 * P - q) P
    apply Nat.coprime_of_dvd
    intro r hr hrd hrP
    have hrq : r ∣ q := by
      have hd := Nat.dvd_sub (dvd_mul_of_dvd_right hrP 4) hrd
      rwa [Nat.sub_sub_self (by omega : q ≤ 4 * P)] at hd
    have hEq := (Nat.prime_dvd_prime_iff_eq hr hqp).mp hrq
    have hle := Nat.le_of_dvd (by omega : 0 < P) hrP
    omega

theorem aSeq_coprime_of_lt {j n : ℕ} (h : j < n) : Nat.Coprime (aSeq n) (aSeq j) := by
  let i : Fin n := ⟨j, h⟩
  have hd := Finset.dvd_prod_of_mem (fun i : Fin n => aSeq i.1) (Finset.mem_univ i)
  exact (aSeq_coprime_prod n).coprime_dvd_right hd

#print axioms two_le_aSeq
#print axioms aSeq_coprime_prod
#print axioms aSeq_coprime_of_lt

end OMA.S_oeis_a068192
