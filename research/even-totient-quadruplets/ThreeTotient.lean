import Mathlib

theorem three_dvd_totient_iff {m : ℕ} (hm : 0 < m) :
    3 ∣ m.totient ↔ 9 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 1 := by
  have h3 : Nat.Prime 3 := by decide
  have mod_sub_one {p : ℕ} (hp : p.Prime) : 3 ∣ p - 1 ↔ p % 3 = 1 := by
    have hp' := hp.two_le
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  constructor
  · revert hm
    refine Nat.recOnPrimeCoprime (motive := fun n => 0 < n → 3 ∣ n.totient →
      9 ∣ n ∨ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q % 3 = 1) ?_ ?_ ?_ m
    · omega
    · intro p n hp _ ht
      cases n with
      | zero => simp at ht
      | succ n =>
        rw [Nat.totient_prime_pow_succ hp, h3.dvd_mul] at ht
        rcases ht with ht | ht
        · have h := (Nat.dvd_prime hp).mp (h3.dvd_of_dvd_pow ht)
          have hEq : p = 3 := by omega
          subst p
          have hn : 0 < n := by
            by_contra! hn
            have : n = 0 := by omega
            subst n
            norm_num at ht
          left
          change 3 ^ 2 ∣ 3 ^ (n + 1)
          exact pow_dvd_pow 3 (by omega)
        · exact Or.inr ⟨p, hp, dvd_pow_self p (by omega), (mod_sub_one hp).mp ht⟩
    · intro a b ha hb hc iha ihb _ ht
      have lift {x : ℕ} (hx : x ∣ a * b)
          (h : 9 ∣ x ∨ ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ q % 3 = 1) :
          9 ∣ a * b ∨ ∃ q : ℕ, q.Prime ∧ q ∣ a * b ∧ q % 3 = 1 := by
        rcases h with h | ⟨q, hq, hqx, hmod⟩
        · exact Or.inl (h.trans hx)
        · exact Or.inr ⟨q, hq, hqx.trans hx, hmod⟩
      rw [Nat.totient_mul hc, h3.dvd_mul] at ht
      rcases ht with ht | ht
      · exact lift (dvd_mul_right a b) (iha (by omega) ht)
      · exact lift (dvd_mul_left b a) (ihb (by omega) ht)
  · rintro (h | ⟨q, hq, hqm, hmod⟩)
    · exact (by decide : 3 ∣ Nat.totient 9).trans (Nat.totient_dvd_of_dvd h)
    · have hh : 3 ∣ q.totient := by
        rw [Nat.totient_prime hq]
        exact (mod_sub_one hq).mpr hmod
      exact hh.trans (Nat.totient_dvd_of_dvd hqm)

#print axioms three_dvd_totient_iff
