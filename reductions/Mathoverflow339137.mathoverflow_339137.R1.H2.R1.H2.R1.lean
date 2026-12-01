import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1
import Mathlib

/-!
# Coefficient windows for binary polynomial products

For normalized real factors of degrees D < E, a window of exceptional
coefficients in the larger factor shrinks by E-D in the smaller one.
We apply this over the rational subring and over the ring generated
by one irrational coefficient. Credit: @William7743.
-/

namespace ZeroOneBands

open Polynomial Finset.HasAntidiagonal

/-- A normalized factor with coefficients in a subring through degree `N`
forces the same coefficient condition on its cofactor. -/
theorem prefix_transfer (S : Subring ℝ) (P Q : ℝ[X]) (hp0 : P.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n ∈ S) (N : ℕ)
    (hp : ∀ i ≤ N, P.coeff i ∈ S) : ∀ i ≤ N, Q.coeff i ∈ S := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    let term : ℕ × ℕ → ℝ := fun p => P.coeff p.1 * Q.coeff p.2
    have hmem : (0, i) ∈ antidiagonal i := by simp
    have hsum : (∑ p ∈ (antidiagonal i).erase (0, i), term p) ∈ S := by
      refine S.sum_mem ?_
      intro p hp'
      obtain ⟨a, b⟩ := p
      have hab : a + b = i :=
        mem_antidiagonal.mp (Finset.mem_of_mem_erase hp')
      have hne : (a, b) ≠ (0, i) := Finset.ne_of_mem_erase hp'
      have ha : a ≠ 0 := by
        intro ha
        apply hne
        subst a
        simp_all
      exact S.mul_mem (hp a (by omega)) (ih b (by omega) (by omega))
    have hsplit : (∑ p ∈ (antidiagonal i).erase (0, i), term p) +
        Q.coeff i = (P * Q).coeff i := by
      rw [coeff_mul]
      change _ + Q.coeff i = ∑ p ∈ antidiagonal i, term p
      rw [← Finset.sum_erase_add (antidiagonal i) term hmem]
      simp [term, hp0]
    have hcoeff : Q.coeff i = (P * Q).coeff i -
        (∑ p ∈ (antidiagonal i).erase (0, i), term p) := by
      simp [← hsplit]
    rw [hcoeff]
    exact S.sub_mem (hR i) hsum

/-- For two normalized factors, the coefficient condition through degree `N`
holds for either factor exactly when it holds for the other. -/
theorem prefix_transfer_iff (S : Subring ℝ) (P Q : ℝ[X])
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hR : ∀ n, (P * Q).coeff n ∈ S) (N : ℕ) :
    (∀ i ≤ N, P.coeff i ∈ S) ↔ (∀ i ≤ N, Q.coeff i ∈ S) :=
  ⟨prefix_transfer S P Q hp0 hR N,
    prefix_transfer S Q P hq0 (by simpa [mul_comm Q P] using hR) N⟩

end ZeroOneBands




open Polynomial

namespace ZeroOneBands

theorem isIntegral_coeff_of_monic_mul_binary {P Q : ℝ[X]} (hP : P.Monic) (hQ : Q.Monic)
    (h : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1) (i : ℕ) :
    IsIntegral ℤ (P.coeff i) := by
  have hlift : P * Q ∈ Polynomial.lifts (algebraMap ℤ ℝ) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro n
    rcases h n with hn | hn
    · exact ⟨0, by rw [map_zero, hn]⟩
    · exact ⟨1, by rw [map_one, hn]⟩
  obtain ⟨F, hF⟩ := (Polynomial.mem_lifts _).mp hlift
  have hFmonic : F.Monic := by
    apply Polynomial.monic_of_injective (f := algebraMap ℤ ℝ)
      (FaithfulSMul.algebraMap_injective ℤ ℝ)
    rw [hF]
    exact hP.mul hQ
  exact Polynomial.isIntegral_coeff_of_dvd F P hFmonic hP ⟨Q, hF⟩ i

theorem exists_intCast_eq_of_isIntegral_ratCast {q : ℚ} (h : IsIntegral ℤ (q : ℝ)) :
    ∃ z : ℤ, (z : ℝ) = (q : ℝ) := by
  have hq : IsIntegral ℤ q :=
    (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ ℝ)).mp h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hq
  refine ⟨z, ?_⟩
  exact_mod_cast hz

theorem exists_intCast_eq_coeff_of_monic_mul_binary {P Q : ℝ[X]} (hP : P.Monic)
    (hQ : Q.Monic) (h : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    {i : ℕ} {q : ℚ} (hi : P.coeff i = (q : ℝ)) :
    ∃ z : ℤ, (z : ℝ) = P.coeff i := by
  rw [hi]
  exact exists_intCast_eq_of_isIntegral_ratCast (hi ▸ isIntegral_coeff_of_monic_mul_binary hP hQ h i)

end ZeroOneBands


namespace ZeroOneBands
open Polynomial

/-- A block of possibly exceptional coefficients shrinks by the degree gap
when transferred from the larger factor to the smaller one. -/
theorem shrink_window (S : Subring ℝ) (P Q : ℝ[X])
    (hQ : Q.Monic) (hq0 : Q.coeff 0 = 1)
    (hd : P.natDegree ≤ Q.natDegree) (hr : ∀ n, (P*Q).coeff n ∈ S)
    (L width : ℕ) (hout : ∀ i, i < L ∨ L + width + (Q.natDegree - P.natDegree) ≤ i → Q.coeff i ∈ S) :
    ∀ i, i < L ∨ L + width ≤ i → P.coeff i ∈ S := by
  have hqp : ∀ n, (Q*P).coeff n ∈ S := by simpa [mul_comm] using hr
  have hrq0 : Q.reverse.coeff 0 = 1 := by rw [coeff_zero_reverse]; exact hQ.leadingCoeff
  have hrev : ∀ n, (Q.reverse*P.reverse).coeff n ∈ S := by
    intro n
    rw [← reverse_mul_of_domain, coeff_reverse]
    exact hqp _
  intro i outside
  by_cases hi : i < L
  · exact prefix_transfer S Q P hq0 hqp i (fun j hj => hout _ (Or.inl (by omega))) i le_rfl
  by_cases hiD : i ≤ P.natDegree
  · have high (j : ℕ) (hj : j ≤ P.natDegree-i) : Q.reverse.coeff j ∈ S := by
      rw [coeff_reverse, revAt_le (by omega : j ≤ Q.natDegree)]
      exact hout _ (Or.inr (by omega))
    have ht := prefix_transfer S Q.reverse P.reverse hrq0 hrev (P.natDegree-i) high _ le_rfl
    rwa [coeff_reverse, revAt_le (by omega : P.natDegree-i ≤ P.natDegree),
      Nat.sub_sub_self hiD] at ht
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i)]
    exact S.zero_mem

theorem erase_window (S : Subring ℝ) (P Q : ℝ[X])
    (hQ : Q.Monic) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hd : P.natDegree ≤ Q.natDegree) (hr : ∀ n, (P*Q).coeff n ∈ S)
    (L : ℕ) (hout : ∀ i, i < L ∨ L + (Q.natDegree - P.natDegree) ≤ i → Q.coeff i ∈ S) :
    (∀ i, P.coeff i ∈ S) ∧ (∀ i, Q.coeff i ∈ S) := by
  have h := shrink_window S P Q hQ hq0 hd hr L 0 (by simpa using hout)
  have hall (i : ℕ) : P.coeff i ∈ S := h i (by omega)
  exact ⟨hall, fun i => prefix_transfer S P Q hp0 hr i (fun j _ => hall j) i le_rfl⟩

end ZeroOneBands
namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1
open Polynomial Mathoverflow339137 ZeroOneBands
open OMA.R_Mathoverflow339137_mathoverflow_339137_R1

/-- One irrational position in the smaller factor. The two specified cofactor
coefficients are irrational and the entire cofactor lies in the order generated by that entry. -/
def H1 : Prop := ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
  P.coeff 0 = 1 → Q.coeff 0 = 1 → 7 ≤ P.natDegree → P.natDegree < Q.natDegree →
  IsZeroOne (P*Q) → (∃ k < (P*Q).natDegree, (P*Q).coeff k = 0) →
  P.reverse ≠ P → Q.reverse ≠ Q →
  ∀ i, P.coeff i ∉ (Rat.castHom ℝ).range →
  (∀ j, j ≠ i → P.coeff j = 0 ∨ P.coeff j = 1) →
  (∀ j, Q.coeff j ∈ Subring.closure {P.coeff i}) →
  Q.coeff i ∉ (Rat.castHom ℝ).range →
  Q.coeff (i + (Q.natDegree-P.natDegree)) ∉ (Rat.castHom ℝ).range → False

/-- Two distinct irrational positions in the smaller factor. Any interval
of their separation plus the degree gap misses an irrational cofactor entry. -/
def H2 : Prop := ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
  P.coeff 0 = 1 → Q.coeff 0 = 1 → 7 ≤ P.natDegree → P.natDegree < Q.natDegree →
  IsZeroOne (P*Q) → (∃ k < (P*Q).natDegree, (P*Q).coeff k = 0) →
  P.reverse ≠ P → Q.reverse ≠ Q →
  ∀ i j, i < j → P.coeff i ∉ (Rat.castHom ℝ).range → P.coeff j ∉ (Rat.castHom ℝ).range →
  (∀ L, ∃ t, (t < L ∨ L+(j-i)+(Q.natDegree-P.natDegree) ≤ t) ∧
    Q.coeff t ∉ (Rat.castHom ℝ).range) →
  (∀ (S : Subring ℝ) (L : ℕ),
    (∀ t, t < L ∨ L+(Q.natDegree-P.natDegree) ≤ t → Q.coeff t ∈ S) →
    (∀ t, P.coeff t ∈ S) ∧ (∀ t, Q.coeff t ∈ S)) → False

private theorem first_outside (S : Subring ℝ) (P Q : ℝ[X]) (hp : P.coeff 0 = 1)
    (hq : Q.coeff 0 = 1) (hr : ∀ n, (P*Q).coeff n ∈ S) (i : ℕ)
    (hprev : ∀ j, j < i → P.coeff j ∈ S) (hi : P.coeff i ∉ S) : Q.coeff i ∉ S := by
  intro hh
  apply hi
  apply prefix_transfer S Q P hq (by simpa [mul_comm] using hr) i _ i le_rfl
  intro j hj
  rcases eq_or_lt_of_le hj with rfl | h
  · exact hh
  · exact prefix_transfer S P Q hp hr j (fun t ht => hprev t (by omega)) _ le_rfl

theorem main : H1 → H2 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.H2 := by
  classical
  intro single several P Q hP hQ hp hq hp0 hq0 hdeg hd hR hgap hpr hqr
  let S := (Rat.castHom ℝ).range
  have binary := (isZeroOne_iff _).mp hR
  have prodmem (T : Subring ℝ) (n : ℕ) : (P*Q).coeff n ∈ T := by
    rcases binary n with h | h
    · rw [h]; exact T.zero_mem
    · rw [h]; exact T.one_mem
  have binary_of_mem (i : ℕ) (hi : P.coeff i ∈ S) : P.coeff i = 0 ∨ P.coeff i = 1 := by
    obtain ⟨q,h⟩ := hi
    obtain ⟨z,hz⟩ := exists_intCast_eq_coeff_of_monic_mul_binary hP hQ binary (q := q) h.symm
    have h0 : (0 : ℝ) ≤ z := by rw [hz]; exact hp i
    have h1 : (z : ℝ) ≤ 1 := by rw [hz]; exact coeff_le_one hQ hp hq binary i
    have a : 0 ≤ z := by exact_mod_cast h0
    have b : z ≤ 1 := by exact_mod_cast h1
    rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · left; simpa using hz.symm
    · right; simpa using hz.symm
  by_contra hn
  have bad : ∃ i, P.coeff i ∉ S := by
    by_contra! hh
    exact hn ((isZeroOne_iff _).mpr fun i => binary_of_mem i (hh i))
  obtain ⟨i,hi⟩ := bad
  by_cases htwo : ∃ j, j ≠ i ∧ P.coeff j ∉ S
  · obtain ⟨k,hki,hk⟩ := htwo
    have pair (a b : ℕ) (hab : a < b) (ha : P.coeff a ∉ S) (hb : P.coeff b ∉ S) : False := by
      apply several P Q hP hQ hp hq hp0 hq0 hdeg hd hR hgap hpr hqr a b hab ha hb
      · intro L
        by_contra! h
        have tr := shrink_window S P Q hQ hq0 hd.le (prodmem S) L (b-a) h
        by_cases low : a < L
        · exact ha (tr _ (Or.inl low))
        · exact hb (tr _ (Or.inr (by omega)))
      · intro T L hout
        exact erase_window T P Q hQ hp0 hq0 hd.le (prodmem T) L hout
    rcases lt_or_gt_of_ne hki with h | h
    · exact pair k i h hk hi
    · exact pair i k h hi hk
  · have elsewhere (j : ℕ) (hne : j ≠ i) : P.coeff j ∈ S := by
      by_contra h
      exact htwo ⟨j,hne,h⟩
    have zero_one (j : ℕ) (hne : j ≠ i) := binary_of_mem j (elsewhere j hne)
    have hiD : i ≤ P.natDegree := by
      by_contra! h
      apply hi
      rw [coeff_eq_zero_of_natDegree_lt h]
      exact S.zero_mem
    apply single P Q hP hQ hp hq hp0 hq0 hdeg hd hR hgap hpr hqr i hi zero_one
    · let T : Subring ℝ := Subring.closure {P.coeff i}
      have hT (n : ℕ) : P.coeff n ∈ T := by
        rcases eq_or_ne n i with rfl | h
        · exact Subring.subset_closure (Set.mem_singleton _)
        · rcases zero_one n h with hz | hz
          · rw [hz]; exact T.zero_mem
          · rw [hz]; exact T.one_mem
      exact fun j => prefix_transfer T P Q hp0 (prodmem T) j (fun n _ => hT n) j le_rfl
    · exact first_outside S P Q hp0 hq0 (prodmem S) i (fun j hj => elsewhere j (by omega)) hi
    · have revmem (n : ℕ) : (P.reverse*Q.reverse).coeff n ∈ S := by
        rw [← reverse_mul_of_domain, coeff_reverse]; exact prodmem S _
      have flip : P.reverse.coeff (P.natDegree-i) = P.coeff i := by
        rw [coeff_reverse, revAt_le (by omega : P.natDegree-i ≤ P.natDegree), Nat.sub_sub_self hiD]
      have hh := first_outside S P.reverse Q.reverse (by rw [coeff_zero_reverse]; exact hP.leadingCoeff)
        (by rw [coeff_zero_reverse]; exact hQ.leadingCoeff) revmem (P.natDegree-i) (by
          intro j hj
          rw [coeff_reverse, revAt_le (by omega : j ≤ P.natDegree)]
          exact elsewhere _ (by omega)) (flip ▸ hi)
      rw [coeff_reverse, revAt_le (by omega : P.natDegree-i ≤ Q.natDegree)] at hh
      simpa only [show Q.natDegree - (P.natDegree-i) = i+(Q.natDegree-P.natDegree) by omega] using hh

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1