import Mathlib

namespace SchinzelWheel

/-- Every bounded prime sieve for the quartic leaves infinitely many prime
inputs with a composite quartic value. All excluded primes can be avoided at once. -/
theorem quartic_sieve_composites (B L : ℕ) :
    ∃ p : ℕ, L < p ∧ p.Prime ∧ ¬ (p^4+16).Prime ∧
      ∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ p^4+16 := by
  let M := ∏ i ∈ Finset.range (B+1), (2*i+1)
  let a := M+2
  let N := a^4+16
  have oddM : Odd M := by
    suffices hh : ∀ n : ℕ, Odd (∏ i ∈ Finset.range n, (2*i+1)) from hh _
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      exact ih.mul ⟨n, rfl⟩
  have Mpos : 0 < M := by
    dsimp [M]
    exact Finset.prod_pos (fun i _ => by omega)
  have oddA : Odd a := by obtain ⟨u,hu⟩ := oddM; exact ⟨u+1,by dsimp [a]; omega⟩
  have c2 : a.Coprime 2 := Nat.coprime_two_right.mpr oddA
  have cM : a.Coprime M := by
    simpa [a, Nat.coprime_add_self_left] using (Nat.coprime_two_right.mpr oddM).symm
  have cN : a.Coprime N := by
    have h16 : a.Coprime 16 := by simpa using c2.pow_right 4
    exact (Nat.coprime_add_iff_right (dvd_pow_self a (by decide : 4 ≠ 0))).2 h16
  have Npos : 1 < N := by dsimp [N]; omega
  obtain ⟨p,hp,hprime,heq⟩ := Nat.forall_exists_prime_gt_and_modEq (max L a)
    (Nat.ne_of_gt (Nat.mul_pos Mpos (by omega : 0<N))) (cM.mul_right cN)
  have hpa : a < p := lt_of_le_of_lt (le_max_right ..) hp
  have hval : p^4+16 ≡ N [MOD M*N] := (heq.pow 4).add_right 16
  have hfactor : N ∣ p^4+16 := (hval.dvd_iff (dvd_mul_left N M)).2 dvd_rfl
  have hlt : N < p^4+16 := by dsimp [N]; gcongr
  refine ⟨p,lt_of_le_of_lt (le_max_left ..) hp,hprime,?_,?_⟩
  · intro hn
    rcases (Nat.dvd_prime hn).1 hfactor with h | h <;> omega
  intro q hq hB hdiv
  by_cases htwo : q = 2
  · subst q
    have hpo : p % 2 = 1 := (hprime.eq_two_or_odd.resolve_left (by dsimp [a] at hpa; omega))
    have hz := Nat.mod_eq_zero_of_dvd hdiv
    rw [Nat.add_mod,Nat.pow_mod,hpo] at hz
    norm_num at hz
  · obtain ⟨i,hi⟩ := hq.odd_of_ne_two htwo
    have hqm : q ∣ M := by
      rw [hi]
      exact Finset.dvd_prod_of_mem (fun i : ℕ => 2*i+1) (Finset.mem_range.mpr (by omega : i<B+1))
    have pa : p ≡ a [MOD q] := heq.of_dvd (hqm.trans (dvd_mul_right M N))
    have a2 : a ≡ 2 [MOD q] := by
      change (M+2)%q = 2%q
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hqm, zero_add, Nat.mod_mod]
    have v32 : p^4+16 ≡ 32 [MOD q] := ((pa.trans a2).pow 4).add_right 16
    have hd : q ∣ 2^5 := (v32.dvd_iff dvd_rfl).1 hdiv
    exact htwo ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow hd))

#print axioms quartic_sieve_composites
end SchinzelWheel
