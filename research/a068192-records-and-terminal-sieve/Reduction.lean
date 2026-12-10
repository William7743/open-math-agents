import OMAReductions.R_oeis_a068192_R1
import Reflect
import Sieve
import Window

namespace OMA.R_oeis_a068192_R1_H3_R1

open OMA.S_oeis_a068192 PrimeGap H3Sieve

/-- At a record in a certified prime prefix, a short Goldbach split exists.
Every prefix test uses primality, a proper factor, or arithmetic on the supplied entries. -/
def H1 : Prop := ∀ (n : ℕ), 1000 ≤ n → ∀ x : ℕ → ℕ, x 0 = 2 →
  (∀ i, i+1 ≤ n → let F := 4 * ∏ j : Fin (i+1), x j.val
    2 ≤ x (i+1) ∧ x (i+1) < F ∧ (F - x (i+1)).Prime ∧
    ∀ e, 2 ≤ e → e < x (i+1) → ∃ q : ℕ, q.Prime ∧ q^2 ≤ F-e ∧ q ∣ F-e) →
  (∀ i ≤ n, (x i).Prime) →
  (∀ i, 1000 ≤ i → i < n → x i < x n) →
  let F := 4 * ∏ j : Fin n, x j.val
  ∃ d : ℕ, d.Prime ∧ d < F ∧ (F-d).Prime ∧
    d < (2 * Nat.sqrt (Nat.sqrt (n^3)) + 1)^2

/-- At the first composite term the offsets surviving the factorial sieve cannot
be covered by distinct intermediate prime divisors. At most one index is eligible. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → (∀ i < n, (aSeq i).Prime) → ¬(aSeq n).Prime →
  let F := 4 * ∏ j : Fin n, aSeq j.val
  let W := (2 * Nat.sqrt (Nat.sqrt (n^3)) + 1)^2
  let S := (Finset.Ico 2 W).filter fun d => Nat.Coprime (F-d) W.factorial
  ¬∃ q : ℕ → ℕ, Set.InjOn q (↑S : Set ℕ) ∧
    ∀ d ∈ S, (q d).Prime ∧ W < q d ∧ q d ^ 2 ≤ F-d ∧ q d ∣ F-d

private theorem term_at {n : ℕ} (hn : 1000 ≤ n) :
    aSeq n = offset (center aSeq n) := by
  cases n with
  | zero => omega
  | succ m => exact term_succ m

private theorem short_iff {n : ℕ} (hn : 1000 ≤ n) :
    (∃ p : ℕ, p.Prime ∧ p < center aSeq n - 1 ∧ center aSeq n - p < width n) ↔
      aSeq n < width n := by
  let F := center aSeq n
  have hf : 5 ≤ F := (by decide : 5≤8).trans (center_ge_eight (by omega))
  obtain ⟨hd,hF,hp,least⟩ := offset_spec hf
  rw [term_at hn]
  change (∃ p : ℕ, p.Prime ∧ p < F - 1 ∧ F-p < width n) ↔ offset F < width n
  constructor
  · rintro ⟨p,hp',hlt,hclose⟩
    have e : F-(F-p)=p := by omega
    exact (least (F-p) (by omega) (by have := hp'.two_le; omega) (e.symm ▸ hp')).trans_lt hclose
  · intro bound
    exact ⟨F-offset F,hp,by omega,by rwa [Nat.sub_sub_self (by omega)]⟩

theorem main : H1 → H2 → OMA.R_oeis_a068192_R1.H3 := by
  intro onRecord onComposite
  have bound : ∀ n, 1000 ≤ n → (∀ i < n, (aSeq i).Prime) → aSeq n < width n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn prior
      by_cases prime : (aSeq n).Prime
      · by_cases record : ∀ i, 1000 ≤ i → i<n → aSeq i < aSeq n
        · have hcert : certPrefix aSeq n := certPrefix_iff.mpr (fun _ _ => rfl)
          have allp : ∀ i ≤ n, (aSeq i).Prime := by
            intro i hi
            rcases lt_or_eq_of_le hi with h|rfl
            · exact prior i h
            · exact prime
          obtain ⟨d,dp,df,dc,dw⟩ := onRecord n hn aSeq hcert.1 hcert.2 allp record
          have hf : 5 ≤ center aSeq n := (by decide : 5≤8).trans (center_ge_eight (by omega))
          rw [term_at hn]
          exact ((offset_spec hf).2.2.2 d dp.two_le df dc).trans_lt dw
        · push Not at record
          obtain ⟨i,hi,hin,prev⟩ := record
          have smaller := ih i hin hi (fun j hj => prior j (hj.trans hin))
          exact (prev.trans_lt smaller).trans_le (width_mono hin.le)
      · apply (short_iff hn).mp
        by_contra none
        exact onComposite n hn prior prime
          ((no_prime_iff_certificate (width_ge_three hn) (width_small hn)).mp none)
  intro n hn prior
  exact (short_iff hn).mpr (bound n hn prior)

end OMA.R_oeis_a068192_R1_H3_R1

#print axioms OMA.R_oeis_a068192_R1_H3_R1.main
