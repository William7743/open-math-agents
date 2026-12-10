import Coprime

/-!
The alternative least-Goldbach-summand construction was proposed by Carl R. White
in the comments on https://oeis.org/A068192. The strict predecessor convention
is the one in the upstream definition by @Dugongue.
-/

namespace PrimeGap
open OMA.S_oeis_a068192

def center (a : ℕ → ℕ) (n : ℕ) := 4 * ∏ j : Fin n, a j.val
noncomputable def offset (F : ℕ) := F - prevPrime (F-1)

theorem center_ge_eight {n : ℕ} (hn : n ≠ 0) : 8 ≤ center aSeq n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : 2 ≤ ∏ j : Fin (m+1), aSeq j.val := by
    let j : Fin (m+1) := ⟨0, by omega⟩
    exact (two_le_aSeq j.val).trans (Nat.le_of_dvd
      (Finset.prod_pos (fun i _ => by have := two_le_aSeq i.val; omega))
      (Finset.dvd_prod_of_mem (fun i : Fin (m+1) => aSeq i.val) (Finset.mem_univ j)))
  exact Nat.mul_le_mul_left 4 h

theorem term_succ (n : ℕ) : aSeq (n+1) = offset (center aSeq (n+1)) := by
  rw [aSeq]; rfl

theorem offset_spec {F : ℕ} (hF : 5 ≤ F) :
    2 ≤ offset F ∧ offset F < F ∧ (F-offset F).Prime ∧
    ∀ d, 2 ≤ d → d < F → (F-d).Prime → offset F ≤ d := by
  have bounded : BddAbove {q : ℕ | q < F-1 ∧ q.Prime} := ⟨F, fun q hq => by
    have := hq.1; omega⟩
  have nonempty : Set.Nonempty {q : ℕ | q < F-1 ∧ q.Prime} := ⟨2,by omega,Nat.prime_two⟩
  have hm : prevPrime (F-1) < F-1 ∧ (prevPrime (F-1)).Prime := Nat.sSup_mem nonempty bounded
  have := hm.2.two_le
  unfold offset
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [Nat.sub_sub_self (by omega)]
    exact hm.2
  · intro d hd hdF hp
    have mem : F-d ∈ {q : ℕ | q < F-1 ∧ q.Prime} := ⟨by omega,hp⟩
    have hh : F-d ≤ prevPrime (F-1) := le_csSup bounded mem
    omega

/-- The least prime summand in a prime-plus-prime expression for F. -/
def GoldStep (F d : ℕ) : Prop :=
  d.Prime ∧ d < F ∧ (F-d).Prime ∧
    ∀ e, e.Prime → e < F → (F-e).Prime → d ≤ e

/-- Relational definition avoids choosing a default when no Goldbach pair exists. -/
def GoldSequence (b : ℕ → ℕ) : Prop :=
  b 0 = 2 ∧ ∀ n, GoldStep (center b (n+1)) (b (n+1))

theorem goldstep_iff {F : ℕ} (hF : 5 ≤ F) :
    GoldStep F (offset F) ↔ (offset F).Prime := by
  refine ⟨fun h => h.1, fun hp => ?_⟩
  obtain ⟨_,hlt,hcomp,hmin⟩ := offset_spec hF
  exact ⟨hp,hlt,hcomp,fun e h₁ h₂ h₃ => hmin e h₁.two_le h₂ h₃⟩

theorem all_prime_iff_gold : (∀ n, (aSeq n).Prime) ↔ GoldSequence aSeq := by
  constructor
  · intro h
    refine ⟨by rw [aSeq], fun n => ?_⟩
    have hF := center_ge_eight (n:=n+1) (by omega)
    rw [term_succ n]
    apply (goldstep_iff (by omega)).mpr
    simpa only [← term_succ n] using h (n+1)
  · intro h n
    cases n with
    | zero => simpa only [aSeq] using Nat.prime_two
    | succ n => exact (h.2 n).1

/-- At the first possible disagreement the original step is smaller. Equality holds
precisely when its offset is prime. -/
theorem common_prefix {b : ℕ → ℕ} (hb : GoldSequence b) (n : ℕ)
    (eq : ∀ i < n+1, aSeq i = b i) :
    aSeq (n+1) ≤ b (n+1) ∧ (aSeq (n+1) = b (n+1) ↔ (aSeq (n+1)).Prime) := by
  have ce : center aSeq (n+1) = center b (n+1) := by
    unfold center
    congr 1
    exact Finset.prod_congr rfl (fun i _ => eq i i.isLt)
  have g := hb.2 n
  rw [← ce] at g
  have hF := center_ge_eight (n:=n+1) (by omega)
  obtain ⟨_,hlt,hp,hmin⟩ := offset_spec (F:=center aSeq (n+1)) (by omega)
  rw [term_succ n]
  have le := hmin (b (n+1)) g.1.two_le g.2.1 g.2.2.1
  exact ⟨le, fun e => e ▸ g.1, fun prime => le_antisymm le (g.2.2.2 _ prime hlt hp)⟩

theorem agree_iff_all_prime {b : ℕ → ℕ} (hb : GoldSequence b) :
    aSeq = b ↔ ∀ n, (aSeq n).Prime := by
  constructor
  · intro e
    exact all_prime_iff_gold.mpr (e.symm ▸ hb)
  · intro h
    funext n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact (show aSeq 0 = 2 by rw [aSeq]).trans hb.1.symm
      | succ n => exact (common_prefix hb n ih).2.mpr (h _)

end PrimeGap
#print axioms PrimeGap.agree_iff_all_prime
#print axioms PrimeGap.common_prefix
