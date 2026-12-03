import FormalConjectures.ErdosProblems.«675»

/-!
# A polynomial criterion for recurrence of sums of two squares

For a positive representable offset `a ≤ n` and shift `(n!)² k`, removing the known norm
factor `a` leaves `1 + ((n!)² / a) k`. Different offsets give coprime cofactors: a shared
prime would divide the difference of the offsets, but no prime at most `n` divides a cofactor.
Thus one norm test on their product checks the entire positive pattern.

The factorial-square protection of negative offsets also appears in ordinarybob's
open-math-agents PR #144094. The passage from unrestricted positive recurrence to modular
recurrence is the cumulative-returns argument in board note #1064357. The equivalence below
does not prove existence of the required positive polynomial argument.
-/
namespace Return675

theorem modular (A : Set ℕ)
    (h : ∀ n : ℕ, ∃ r : ℕ, 0 < r ∧ ∀ a ∈ A, 1 ≤ a → a ≤ n → a+r ∈ A)
    (n M : ℕ) (hM : 0 < M) :
    ∃ t : ℕ, 0 < t ∧ M ∣ t ∧ ∀ a ∈ A, 1 ≤ a → a ≤ n → a+t ∈ A := by
  choose r hr hret using h
  let s : ℕ → ℕ := Nat.rec 0 (fun _ v => v + r (n+v))
  have hs (j : ℕ) : s (j+1) = s j + r (n+s j) := rfl
  have hmono : StrictMono s := strictMono_nat_of_lt_succ (fun j => by rw [hs]; exact Nat.lt_add_of_pos_right (hr _))
  have hdiff (j : ℕ) : ∀ i ≤ j, ∀ a ∈ A, 1 ≤ a → a ≤ n → a+(s j-s i) ∈ A := by
    induction j with
    | zero =>
      intro i hi a ha _ _
      have hi0 : i=0 := by omega
      simpa [hi0] using ha
    | succ j ih =>
      intro i hi a ha h1 hn
      rcases eq_or_lt_of_le hi with he | hl
      · subst i; simpa using ha
      · have hij : i ≤ j := by omega
        have hsi := hmono.monotone hij
        have hp := ih i hij a ha h1 hn
        have hmove := hret (n+s j) (a+(s j-s i)) hp (by omega) (by omega)
        rw [hs]
        convert hmove using 1; omega
  let res : Fin (M+1) → Fin M := fun i => ⟨s i % M, Nat.mod_lt _ hM⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt res (by simp)
  have lift (i j : Fin (M+1)) (hlt : i < j) (he : res i = res j) :
      ∃ t : ℕ, 0 < t ∧ M ∣ t ∧ ∀ a ∈ A, 1 ≤ a → a ≤ n → a+t ∈ A := by
    have hlt' := hmono (show i.val < j.val from hlt)
    exact ⟨s j-s i, by omega, (Nat.modEq_iff_dvd' hlt'.le).1 (congrArg Fin.val he), hdiff j i hlt.le⟩
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact lift i j hl he
  · exact lift j i hl he.symm

private theorem parity_dvd (n a t : ℕ) (h1 : 1 ≤ a) (hn : a ≤ n) (ht : n.factorial^2 ∣ t)
    (hb : ¬ ∀ q : ℕ, q.Prime → q%4=3 → Even (a.factorization q)) :
    ¬ ∀ q : ℕ, q.Prime → q%4=3 → Even ((a+t).factorization q) := by
  push Not at hb
  obtain ⟨q,hq,hm,ho⟩ := hb
  have hqa : q ∣ a := by
    by_contra hd
    exact ho (by simp [Nat.factorization_eq_zero_of_not_dvd hd])
  have hqt : a*q ∣ t := dvd_trans (by
    rw [pow_two]
    exact Nat.mul_dvd_mul (Nat.dvd_factorial h1 hn) (Nat.dvd_factorial hq.pos ((Nat.le_of_dvd h1 hqa).trans hn))) ht
  obtain ⟨k,rfl⟩ := hqt
  intro hall
  have he := hall q hq hm
  have hnd : ¬ q ∣ 1+q*k := by
    intro hd
    have : q ∣ 1 := (Nat.dvd_add_iff_left (dvd_mul_right q k)).mpr hd
    exact hq.not_dvd_one this
  rw [show a+a*q*k=a*(1+q*k) by ring,
    Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnd,add_zero] at he
  exact ho he

theorem normalized :
    let A := {a : ℕ | ∀ q : ℕ, q.Prime → q%4=3 → Even (a.factorization q)}
    Erdos675.HasTranslationProperty A ↔
      ∀ n : ℕ, ∃ r : ℕ, 0 < r ∧ ∀ a ∈ A, 1 ≤ a → a ≤ n → a+r ∈ A := by
  dsimp only
  constructor
  · intro h n
    obtain ⟨t,ht,hall⟩ := h n
    exact ⟨t,ht,fun a ha h1 hn => (hall a h1 hn).1 ha⟩
  · intro h n
    obtain ⟨t,ht,hd,hret⟩ := modular _ h n (n.factorial^2) (pow_pos (Nat.factorial_pos _) _)
    exact ⟨t,ht,fun a h1 hn => ⟨fun ha => hret a ha h1 hn,fun ha => by
      by_contra hbad
      exact parity_dvd n a t h1 hn hd hbad ha⟩⟩
end Return675

open scoped BigOperators

namespace Cofactor675

def cofactor (n k a : ℕ) : ℕ := 1 + (n.factorial ^ 2 / a) * k

private theorem dvd_factorial_sq (n a : ℕ) (ha : 0 < a) (han : a ≤ n) :
    a ∣ n.factorial ^ 2 := by
  rw [pow_two]
  exact dvd_mul_of_dvd_left (Nat.dvd_factorial ha han) _

theorem mul_cofactor (n k a : ℕ) (ha : 0 < a) (han : a ≤ n) :
    a * cofactor n k a = a + n.factorial ^ 2 * k := by
  unfold cofactor
  rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm a (_ / a),
    Nat.div_mul_cancel (dvd_factorial_sq n a ha han)]

private theorem not_dvd_cofactor (n k a p : ℕ) (ha : 0 < a) (han : a ≤ n)
    (hp : Nat.Prime p) (hpn : p ≤ n) : ¬ p ∣ cofactor n k a := by
  have hd : p ∣ n.factorial ^ 2 / a := (Nat.dvd_div_iff_mul_dvd (dvd_factorial_sq n a ha han)).2 (by
    rw [pow_two]
    exact Nat.mul_dvd_mul (Nat.dvd_factorial ha han) (Nat.dvd_factorial hp.pos hpn))
  intro h
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hd k)).mpr h)

private theorem coprime_of_lt (n k a b : ℕ) (ha : 0 < a) (hab : a < b) (hbn : b ≤ n) :
    Nat.Coprime (cofactor n k a) (cofactor n k b) := by
  by_contra h
  obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpan : p ∣ a + n.factorial ^ 2 * k := by
    rw [← mul_cofactor n k a ha (hab.le.trans hbn)]
    exact dvd_mul_of_dvd_right hpa _
  have hpbn : p ∣ b + n.factorial ^ 2 * k := by
    rw [← mul_cofactor n k b (ha.trans hab) hbn]
    exact dvd_mul_of_dvd_right hpb _
  have hdiff : p ∣ b - a := by
    convert Nat.dvd_sub hpbn hpan using 1
    omega
  exact not_dvd_cofactor n k a p ha (hab.le.trans hbn) hp
    ((Nat.le_of_dvd (by omega) hdiff).trans (Nat.sub_le _ _ |>.trans hbn)) hpa

theorem coprime (n k a b : ℕ) (ha : 0 < a) (han : a ≤ n)
    (hb : 0 < b) (hbn : b ≤ n) (hab : a ≠ b) :
    Nat.Coprime (cofactor n k a) (cofactor n k b) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact coprime_of_lt n k a b ha hlt hbn
  · exact (coprime_of_lt n k b a hb hgt han).symm

theorem pairwise_coprime (n k : ℕ) :
    (Set.Icc 1 n).Pairwise (fun a b => (cofactor n k a).Coprime (cofactor n k b)) := by
  intro a ha b hb hab
  exact coprime n k a b ha.1 ha.2 hb.1 hb.2 hab

def IsSumSq (n : ℕ) : Prop := ∃ x y : ℕ, n = x ^ 2 + y ^ 2

theorem sumSq_iff (n : ℕ) :
    IsSumSq n ↔ ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (n.factorization p) := by
  unfold IsSumSq
  rw [Nat.eq_sq_add_sq_iff]
  constructor
  · intro h p hp hm
    by_cases hd : p ∈ n.primeFactors
    · rw [Nat.factorization_def _ hp]
      exact h p hd hm
    · by_cases hn : n = 0
      · simp [hn]
      · have hnd : ¬ p ∣ n := fun hd' => hd (Nat.mem_primeFactors.mpr ⟨hp, hd', hn⟩)
        simp [Nat.factorization_eq_zero_of_not_dvd hnd]
  · intro h p hp hm
    have hp' := (Nat.mem_primeFactors.mp hp).1
    rw [← Nat.factorization_def _ hp']
    exact h p hp' hm

private theorem sumSq_mul_iff (u v : ℕ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hc : u.Coprime v) : IsSumSq (u * v) ↔ IsSumSq u ∧ IsSumSq v := by
  simp only [sumSq_iff, Nat.factorization_mul hu hv, Finsupp.add_apply]
  constructor
  · intro h
    constructor
    · intro p hp hm
      by_cases hd : p ∣ u
      · have hnd : ¬ p ∣ v := by
          intro hdv
          have hone : p ∣ u.gcd v := Nat.dvd_gcd hd hdv
          rw [hc.gcd_eq_one] at hone
          exact hp.not_dvd_one hone
        simpa [Nat.factorization_eq_zero_of_not_dvd hnd] using h p hp hm
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · intro p hp hm
      by_cases hd : p ∣ v
      · have hnd : ¬ p ∣ u := by
          intro hdu
          have hone : p ∣ u.gcd v := Nat.dvd_gcd hdu hd
          rw [hc.gcd_eq_one] at hone
          exact hp.not_dvd_one hone
        simpa [Nat.factorization_eq_zero_of_not_dvd hnd] using h p hp hm
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · rintro ⟨h₁, h₂⟩ p hp hm
    exact (h₁ p hp hm).add (h₂ p hp hm)

theorem product_sumSq_iff (n k : ℕ) (s : Finset ℕ)
    (hs : ∀ a ∈ s, 0 < a ∧ a ≤ n) :
    IsSumSq (∏ a ∈ s, cofactor n k a) ↔ ∀ a ∈ s, IsSumSq (cofactor n k a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, false_implies, implies_true, iff_true]
    exact ⟨1, 0, by decide⟩
  | insert a s hnot ih =>
    have ha := hs a (Finset.mem_insert_self a s)
    have htail b (hb : b ∈ s) := hs b (Finset.mem_insert_of_mem hb)
    have hne : (∏ b ∈ s, cofactor n k b) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr (fun b _ => by unfold cofactor; omega)
    have hc : (cofactor n k a).Coprime (∏ b ∈ s, cofactor n k b) := by
      refine Nat.Coprime.prod_right fun b hb => ?_
      exact coprime n k a b ha.1 ha.2 (htail b hb).1 (htail b hb).2
        (fun he => hnot (he.symm ▸ hb))
    rw [Finset.prod_insert hnot, sumSq_mul_iff _ _ (by unfold cofactor; omega) hne hc, ih htail]
    simp only [Finset.forall_mem_insert]

#print axioms mul_cofactor
#print axioms pairwise_coprime
#print axioms sumSq_iff
#print axioms product_sumSq_iff

end Cofactor675


namespace Cofactor675

noncomputable def positiveWindow (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 n).filter IsSumSq

theorem mem_positiveWindow {a n : ℕ} :
    a ∈ positiveWindow n ↔ (1 ≤ a ∧ a ≤ n) ∧ IsSumSq a := by
  classical
  simp only [positiveWindow, Finset.mem_filter, Finset.mem_Icc]

private theorem cancel_norm {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hrep : IsSumSq a) :
    IsSumSq (a * b) ↔ IsSumSq b := by
  rw [sumSq_iff, sumSq_iff]
  simp only [Nat.factorization_mul ha.ne' hb.ne', Finsupp.add_apply]
  constructor
  · intro h p hp hm
    obtain ⟨u, hu⟩ := (sumSq_iff a).mp hrep p hp hm
    obtain ⟨v, hv⟩ := h p hp hm
    exact ⟨v-u, by omega⟩
  · intro h p hp hm
    exact ((sumSq_iff a).mp hrep p hp hm).add (h p hp hm)

/-- A single product of integral linear factors tests an entire positive window.
The index starts at one to rule out the original unshifted representation. -/
theorem polynomial_criterion :
    Erdos675.HasTranslationProperty
      {a : ℕ | ∀ p : ℕ, p.Prime → p % 4 = 3 → Even (a.factorization p)} ↔
    ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧
      IsSumSq (∏ a ∈ positiveWindow n, cofactor n k a) := by
  refine Return675.normalized.trans ?_
  have bounds (n : ℕ) : ∀ a ∈ positiveWindow n, 0 < a ∧ a ≤ n :=
    fun _ ha => (mem_positiveWindow.mp ha).1
  constructor
  · intro h n
    obtain ⟨t, ht, hd, hr⟩ := Return675.modular _ h n (n.factorial ^ 2)
      (pow_pos (Nat.factorial_pos n) 2)
    obtain ⟨k, rfl⟩ := hd
    refine ⟨k, Nat.pos_of_mul_pos_left ht, (product_sumSq_iff n k _ (bounds n)).mpr ?_⟩
    intro a ha
    obtain ⟨⟨ha0, han⟩, harep⟩ := mem_positiveWindow.mp ha
    apply (cancel_norm ha0 (by unfold cofactor; omega) harep).mp
    rw [mul_cofactor n k a ha0 han]
    exact (sumSq_iff _).mpr (hr a ((sumSq_iff _).mp harep) ha0 han)
  · intro h n
    obtain ⟨k, hk, hp⟩ := h n
    refine ⟨n.factorial ^ 2 * k, Nat.mul_pos (pow_pos (Nat.factorial_pos n) 2) hk, ?_⟩
    intro a ha ha0 han
    have harep := (sumSq_iff a).mpr ha
    have hmem := mem_positiveWindow.mpr ⟨⟨ha0, han⟩, harep⟩
    have hcof := (product_sumSq_iff n k _ (bounds n)).mp hp a hmem
    apply (sumSq_iff _).mp
    rw [← mul_cofactor n k a ha0 han]
    exact (cancel_norm ha0 (by unfold cofactor; omega) harep).mpr hcof

#print axioms polynomial_criterion

end Cofactor675
