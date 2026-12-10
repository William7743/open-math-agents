import Reduction

open OMA.S_oeis_a068192 PrimeGap H3Sieve
namespace OMA.R_oeis_a068192_R1_H3_R1

/-- Both obligations are necessary. The split is exact for the upstream H3. -/
theorem exact_split : OMA.R_oeis_a068192_R1.H3 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ⟨?_,?_⟩, fun x => main x.1 x.2⟩
  · intro n hn x x0 xs primes _
    have eq := certPrefix_iff.mp (show certPrefix x n from ⟨x0,xs⟩)
    have ce : center x n = center aSeq n := by
      unfold center
      congr 1
      exact Finset.prod_congr rfl fun i _ => eq _ i.isLt.le
    have prior : ∀ i < n, (aSeq i).Prime := fun i hi => (eq i hi.le) ▸ primes i hi.le
    have pn : (aSeq n).Prime := (eq n le_rfl) ▸ primes n le_rfl
    have e : aSeq n = offset (center aSeq n) := by
      cases n with
      | zero => omega
      | succ m => exact term_succ m
    obtain ⟨p,pp,plt,close⟩ := h n hn prior
    have hf : 5 ≤ center aSeq n := (by decide : 5≤8).trans (center_ge_eight (by omega))
    obtain ⟨dlo,dhi,cp,least⟩ := offset_spec hf
    change ∃ d : ℕ, d.Prime ∧ d < center x n ∧ (center x n-d).Prime ∧ d < width n
    rw [ce]
    change p < center aSeq n-1 at plt
    change center aSeq n-p < width n at close
    have ec : center aSeq n-(center aSeq n-p)=p := by omega
    have bound := (least _ (by omega : 2 ≤ center aSeq n-p)
      (by have := pp.two_le; omega) (ec.symm ▸ pp)).trans_lt close
    exact ⟨_,e ▸ pn,dhi,cp,bound⟩
  · intro n hn prior _
    exact fun certificate =>
      ((no_prime_iff_certificate (width_ge_three hn) (width_small hn)).mpr certificate)
        (h n hn prior)

theorem terminal_unique {m n : ℕ} (hm : ∀ i < m, (aSeq i).Prime) (hn : ∀ i < n, (aSeq i).Prime)
    (cm : ¬(aSeq m).Prime) (cn : ¬(aSeq n).Prime) : m = n := by
  rcases lt_trichotomy m n with l|e|r
  · exact (cm (hn _ l)).elim
  · exact e
  · exact (cn (hm _ r)).elim

/-- A composite term within the short-gap bound exhibits a missing small prime. -/
theorem short_composite_misses_prime {n : ℕ} (hn : 1000 ≤ n) (hc : ¬(aSeq n).Prime)
    (hs : aSeq n < width n) :
    ∃ q : ℕ, q.Prime ∧ q ≤ 2 * Nat.sqrt (Nat.sqrt (n^3)) ∧ q ∣ aSeq n ∧
      ¬q ∣ center aSeq n := by
  let q := (aSeq n).minFac
  have htwo := two_le_aSeq n
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ aSeq n := Nat.minFac_dvd _
  have sq : q^2 ≤ aSeq n := Nat.minFac_sq_le_self (by omega) hc
  have small : q ≤ 2 * Nat.sqrt (Nat.sqrt (n^3)) := by
    by_contra! large
    have := Nat.pow_le_pow_left (show 2 * Nat.sqrt (Nat.sqrt (n^3)) + 1 ≤ q by omega) 2
    unfold width at hs
    omega
  have missed : ¬ q ∣ ∏ j : Fin n, aSeq j.val := fun h =>
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd h (aSeq_coprime_prod n)
  refine ⟨q,hp,small,hd,fun h => ?_⟩
  rcases hp.dvd_mul.mp h with h4|hprod
  · have h2 : q ∣ 2 := hp.dvd_of_dvd_pow (show q ∣ 2^2 from h4)
    let j : Fin n := ⟨0,by omega⟩
    have hj := Finset.dvd_prod_of_mem (fun i : Fin n => aSeq i.val) (Finset.mem_univ j)
    exact missed (h2.trans (by simpa only [j,aSeq] using hj))
  · exact missed hprod

end OMA.R_oeis_a068192_R1_H3_R1
#print axioms OMA.R_oeis_a068192_R1_H3_R1.exact_split
#print axioms OMA.R_oeis_a068192_R1_H3_R1.terminal_unique
#print axioms OMA.R_oeis_a068192_R1_H3_R1.short_composite_misses_prime
