import Mathlib

namespace PhiGap

private theorem prod_le_card_mul (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, p) ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha : 2 ≤ a := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hn : a ∉ s := fun hm => (lt_irrefl a) (hmax a hm)
    have hcard : s.card ≤ a - 2 := by
      have hsub : s ⊆ Finset.Ico 2 a :=
        fun p hp => Finset.mem_Ico.mpr ⟨hs' p hp, hmax p hp⟩
      simpa using Finset.card_le_card hsub
    have hstep : a * (s.card + 1) ≤ (s.card + 2) * (a - 1) := by
      have he : a - 1 + 1 = a := by omega
      have hle : s.card + 1 ≤ a - 1 := by omega
      nlinarith only [he, hle, congrArg (fun x => x * (s.card + 1)) he]
    rw [Finset.prod_insert hn, Finset.prod_insert hn, Finset.card_insert_of_notMem hn]
    calc
      a * (∏ p ∈ s, p) ≤ a * ((s.card + 1) * ∏ p ∈ s, (p - 1)) :=
        Nat.mul_le_mul_left a (ih hs')
      _ = (a * (s.card + 1)) * ∏ p ∈ s, (p - 1) := by rw [mul_assoc]
      _ ≤ ((s.card + 2) * (a - 1)) * ∏ p ∈ s, (p - 1) :=
        Nat.mul_le_mul_right _ hstep
      _ = _ := by ring

theorem le_card_succ_mul_totient (n : ℕ) :
    n ≤ (n.primeFactors.card + 1) * n.totient := by
  have hp : ∀ p ∈ n.primeFactors, 2 ≤ p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).two_le
  have hd : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hm => by have := hp p hm; omega
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    n * (∏ p ∈ n.primeFactors, (p - 1)) =
        n.totient * ∏ p ∈ n.primeFactors, p :=
      (Nat.totient_mul_prod_primeFactors n).symm
    _ ≤ n.totient * ((n.primeFactors.card + 1) * ∏ p ∈ n.primeFactors, (p - 1)) :=
      Nat.mul_le_mul_left _ (prod_le_card_mul _ hp)
    _ = _ := by ring

private theorem odd_prod_sq_le (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p ∧ p % 2 = 1) :
    (∏ p ∈ s, p)^2 ≤ (2 * s.card + 1) * (∏ p ∈ s, (p - 1))^2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hmax ih =>
    have ha := hs a (Finset.mem_insert_self a s)
    have hs' : ∀ p ∈ s, 3 ≤ p ∧ p % 2 = 1 :=
      fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have hn : a ∉ s := fun hm => (lt_irrefl a) (hmax a hm)
    have hi : Set.InjOn (fun p : ℕ => p / 2) (↑s : Set ℕ) := by
      intro p hp q hq he
      change p / 2 = q / 2 at he
      have hp' := hs' p (Finset.mem_coe.mp hp)
      have hq' := hs' q (Finset.mem_coe.mp hq)
      omega
    have hcard : s.card ≤ a / 2 - 1 := by
      have hsub : (s.image (fun p => p / 2)) ⊆ Finset.Ico 1 (a / 2) := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        have hp' := hs' p hp
        have hlt := hmax p hp
        exact Finset.mem_Ico.mpr (by omega)
      simpa only [Finset.card_image_of_injOn hi, Nat.card_Ico] using
        Finset.card_le_card hsub
    have hab : 2 * s.card + 3 ≤ a := by omega
    have hstep : a^2 * (2 * s.card + 1) ≤ (2 * (s.card + 1) + 1) * (a - 1)^2 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [show 2 * s.card + 3 + d - 1 = 2 * s.card + 2 + d by omega]
      nlinarith only [Nat.zero_le (s.card * d), Nat.zero_le (d * d), Nat.zero_le d,
        Nat.zero_le s.card]
    rw [Finset.prod_insert hn, Finset.prod_insert hn, Finset.card_insert_of_notMem hn,
      mul_pow, mul_pow]
    calc
      a^2 * (∏ p ∈ s, p)^2 ≤ a^2 * ((2 * s.card + 1) * (∏ p ∈ s, (p - 1))^2) :=
        Nat.mul_le_mul_left _ (ih hs')
      _ = (a^2 * (2 * s.card + 1)) * (∏ p ∈ s, (p - 1))^2 := by rw [mul_assoc]
      _ ≤ ((2 * (s.card + 1) + 1) * (a - 1)^2) * (∏ p ∈ s, (p - 1))^2 :=
        Nat.mul_le_mul_right _ hstep
      _ = _ := by ring

private theorem prime_prod_sq_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p)^2 ≤ 4 * (2 * s.card + 1) * (∏ p ∈ s, (p - 1))^2 := by
  have hodd : ∀ p ∈ s, p ≠ 2 → 3 ≤ p ∧ p % 2 = 1 := by
    intro p hp hne
    have hprime := hs p hp
    exact ⟨by have := hprime.two_le; omega, hprime.eq_two_or_odd.resolve_left hne⟩
  by_cases he : 2 ∈ s
  · let t := s.erase 2
    have ht : (∏ p ∈ t, p)^2 ≤ (2 * t.card + 1) * (∏ p ∈ t, (p - 1))^2 :=
      odd_prod_sq_le t fun p hp => hodd p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1
    have hts : t ⊆ s := Finset.erase_subset _ _
    have htc := Finset.card_le_card hts
    have hni : 2 ∉ t := Finset.notMem_erase _ _
    have hpi : (∏ p ∈ s, p) = 2 * ∏ p ∈ t, p := by
      conv_lhs => rw [← Finset.insert_erase he, Finset.prod_insert hni]
    have hdi : (∏ p ∈ s, (p - 1)) = ∏ p ∈ t, (p - 1) := by
      conv_lhs => rw [← Finset.insert_erase he, Finset.prod_insert hni]
      simp
    rw [hpi, hdi, mul_pow, show (2 : ℕ)^2 = 4 by decide]
    calc
      4 * (∏ p ∈ t, p)^2 ≤ 4 * ((2 * t.card + 1) * (∏ p ∈ t, (p - 1))^2) :=
        Nat.mul_le_mul_left _ ht
      _ = (4 * (2 * t.card + 1)) * (∏ p ∈ t, (p - 1))^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · exact (odd_prod_sq_le s fun p hp => hodd p hp (fun h => he (h ▸ hp))).trans
      (Nat.mul_le_mul_right _ (by omega))

theorem sq_le_card_mul_totient_sq (n : ℕ) :
    n^2 ≤ 4 * (2 * n.primeFactors.card + 1) * n.totient^2 := by
  have hp : ∀ p ∈ n.primeFactors, p.Prime := fun _ => Nat.prime_of_mem_primeFactors
  have hd : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hm => by have := (hp p hm).two_le; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hd 2)
  calc
    n^2 * (∏ p ∈ n.primeFactors, (p - 1))^2 =
        n.totient^2 * (∏ p ∈ n.primeFactors, p)^2 := by
      rw [← mul_pow, ← mul_pow, Nat.totient_mul_prod_primeFactors]
    _ ≤ n.totient^2 *
        (4 * (2 * n.primeFactors.card + 1) * (∏ p ∈ n.primeFactors, (p - 1))^2) :=
      Nat.mul_le_mul_left _ (prime_prod_sq_le _ hp)
    _ = _ := by ring

end PhiGap

#print axioms PhiGap.le_card_succ_mul_totient
#print axioms PhiGap.sq_le_card_mul_totient_sq

