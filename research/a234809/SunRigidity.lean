import Mathlib

namespace SunIsolation

open Nat

private theorem residues (B t : ℕ) (ht : t ≤ B) (n : ℕ) (hn : n ≤ B + 1) :
    ∃ M a : ℕ, 0 < M ∧ a.Coprime M ∧
      ∀ k < n, k ≠ t → ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ a + t ≡ k [MOD q] := by
  induction n with
  | zero =>
    exact ⟨1, 0, by decide, by decide, by omega⟩
  | succ n ih =>
    obtain ⟨M, a, hM, ha, hw⟩ := ih (by omega)
    by_cases hnt : n = t
    · exact ⟨M, a, hM, ha, fun k hk hkt => hw k (by omega) hkt⟩
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (max M B + 1)
    have hMq : M < q := by omega
    have hBq : B < q := by omega
    have hMq' : M.Coprime q := hqp.coprime_iff_not_dvd.mpr
      (fun hd => (Nat.not_le_of_gt hMq) (Nat.le_of_dvd hM hd)) |>.symm
    let r := q + n - t
    have hrt : r + t = q + n := by dsimp [r]; omega
    have hr : r.Coprime q := by
      apply Nat.Coprime.symm
      apply hqp.coprime_iff_not_dvd.mpr
      intro hd
      have hh := hd.modEq_zero_nat.add_right t
      rw [hrt, zero_add] at hh
      have hnew : q + n ≡ n [MOD q] := by simp [Nat.ModEq]
      have heq := hnew.symm.trans hh
      have hnq : n < q := by omega
      change n % q = t % q at heq
      rw [Nat.mod_eq_of_lt hnq, Nat.mod_eq_of_lt (by omega : t < q)] at heq
      exact hnt heq
    obtain ⟨c, hcM, hcq⟩ := Nat.chineseRemainder hMq' a r
    have hcop (m x : ℕ) (h : c ≡ x [MOD m]) (hx : x.Coprime m) :
        c.Coprime m := by
      by_contra hbad
      obtain ⟨d, hd, hdc, hdm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
      exact (Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨d, hd, (h.dvd_iff hdm).mp hdc, hdm⟩) hx
    refine ⟨M * q, c, Nat.mul_pos hM hqp.pos, ?_, ?_⟩
    · exact Nat.Coprime.mul_right (hcop M a hcM ha) (hcop q r hcq hr)
    · intro k hk hkt
      by_cases hkn : k = n
      · subst k
        refine ⟨q, hqp, dvd_mul_left q M, ?_⟩
        have hh := hcq.add_right t
        rw [hrt] at hh
        exact hh.trans (by simp [Nat.ModEq])
      · obtain ⟨d, hd, hdM, hda⟩ := hw k (by omega) hkt
        exact ⟨d, hd, dvd_mul_of_dvd_left hdM q, ((hcM.of_dvd hdM).add_right t).trans hda⟩

theorem exists_isolated_prime (B t L : ℕ) (ht : t ≤ B) :
    ∃ p : ℕ, p.Prime ∧ L + B + 10 < p ∧
      ∀ k ≤ B, k ≠ t → ¬ (p + t - k).Prime := by
  obtain ⟨M, a, hM, ha, hw⟩ := residues B t ht (B + 1) le_rfl
  obtain ⟨p, hlarge, hp, hpa⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (M + L + B + 10) hM.ne' ha
  refine ⟨p, hp, by omega, ?_⟩
  intro k hk hkt hprime
  obtain ⟨q, hqp, hqM, hqa⟩ := hw k (by omega) hkt
  have hmod : p + t ≡ k [MOD q] := ((hpa.of_dvd hqM).add_right t).trans hqa
  have hdiv : q ∣ p + t - k := hmod.symm.dvd'
  have hqle := Nat.le_of_dvd hM hqM
  rcases (Nat.dvd_prime hprime).mp hdiv with h | h
  · exact hqp.ne_one h
  · omega

end SunIsolation

namespace SunOffsets

/-- The even-input admissible offsets before the product cutoff is imposed. -/
def admissible (t : ℕ) : Prop := ∃ r s : ℕ, r.Prime ∧ s.Prime ∧
  2 < r ∧ r < s ∧ t = r+s-1 ∧ (2*t+1).Prime

/-- An actual offset may instead come from the exceptional one-term branch. -/
def realizes (n t : ℕ) : Prop := (n-t).Prime ∧ (t = 1 ∨ ∃ r s : ℕ,
  r.Prime ∧ s.Prime ∧ 2 < r ∧ r < s ∧ r*s < n ∧ t = r+s-1 ∧ (2*t+1).Prime)

theorem admissible_odd {t : ℕ} (ht : admissible t) : Odd t := by
  obtain ⟨r,s,hr,hs,h2,hrs,rfl,_⟩ := ht
  have hro := hr.odd_of_ne_two (by omega)
  have hso := hs.odd_of_ne_two (by omega)
  obtain ⟨a,ha⟩ := hro
  obtain ⟨b,hb⟩ := hso
  exact ⟨a+b, by omega⟩

/-- A positive-density progression of starting points admits entire blocks
of consecutive even inputs with no prime-producing offset below the cutoff. -/
theorem composite_blocks (B K : ℕ) :
    ∃ M a : ℕ, 0 < M ∧ ∀ j i t : ℕ, i < K → t ≤ B →
      Even (M*j+a+2*i) ∧ ¬ (M*j+a+2*i-t).Prime := by
  let A := 2*B+4
  let M := (A+2*K).factorial
  have hM : 0 < M := Nat.factorial_pos _
  have h2 : 2 ∣ M := Nat.dvd_factorial (by decide) (by dsimp [A]; omega)
  refine ⟨M, M+A, hM, ?_⟩
  intro j i t hi ht
  let w := A+2*i-t
  have hw : 2 ≤ w := by dsimp [w,A]; omega
  have hd : w ∣ M := Nat.dvd_factorial (by omega) (by dsimp [w]; omega)
  have e : M*j+(M+A)+2*i-t = M*(j+1)+w := by dsimp [w]; rw [Nat.mul_succ]; omega
  constructor
  · rw [even_iff_two_dvd]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left h2 _) (dvd_add h2 (by dsimp [A]; omega)))
      (dvd_mul_right _ _)
  · rw [e]
    intro hp
    have hdiv : w ∣ M*(j+1)+w := dvd_add (dvd_mul_of_dvd_left hd _) (dvd_refl _)
    have hpos : 0 < M*(j+1) := Nat.mul_pos hM (by omega)
    rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

/-- Away from the smaller prime 3, the complementary prime is larger than the
offset prime. At 3, only three order-reversing gaps can occur. -/
theorem prime_order {n r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (h2 : 2 < r) (hrs : r < s) (hprod : r*s < n)
    (hp : (n-(r+s-1)).Prime) (hq : (2*(r+s-1)+1).Prime) (he : Even n)
    (hle : n-(r+s-1) ≤ 2*(r+s-1)+1) :
    r = 3 ∧ (n = 3*s+7 ∨ n = 3*s+5 ∨ n = 3*s+1) := by
  have oddR := hr.odd_of_ne_two (by omega)
  have oddS := hs.odd_of_ne_two (by omega)
  obtain ⟨i, hi⟩ := oddR
  obtain ⟨j, hj⟩ := oddS
  have hr3 : r = 3 := by
    by_contra! hn
    have gr : 5 ≤ r := by omega
    have gs : 7 ≤ s := by omega
    have hu : n+2 ≤ 3*r+3*s := by omega
    obtain ⟨u,hu'⟩ := Nat.exists_eq_add_of_le gr
    obtain ⟨v,hv'⟩ := Nat.exists_eq_add_of_le gs
    rw [hu',hv'] at hu hprod
    nlinarith [Nat.zero_le (u*v)]
  rw [hr3] at hrs hq hp hprod hle ⊢
  have hq3 : ¬ 3 ∣ 2*(3+s-1)+1 := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h | h <;> omega
  have hs3 : ¬ 3 ∣ s := by
    intro h
    rcases (Nat.dvd_prime hs).mp h with h | h <;> omega
  have hrem : s = 3*(s/3)+1 := by
    have hdiv := Nat.mod_add_div s 3
    have hlt := Nat.mod_lt s (by decide : 0 < 3)
    by_contra hn
    by_cases h0 : s%3=0
    · exact hs3 ⟨s/3, by omega⟩
    · exact hq3 ⟨2*(s/3)+3, by omega⟩
  have hp3 : n ≠ 3*s+3 := by
    rintro rfl
    have h : 3 ∣ 3*s+3-(3+s-1) := ⟨2*(s/3)+1, by omega⟩
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  obtain ⟨v,hv⟩ := he
  exact ⟨rfl, by omega⟩

/-- For inputs divisible by three the smaller factor cannot be three.
The upper bound on the offset prime is attained at n = 4146. -/
theorem multiple_of_three {n r s : ℕ} (hn : n%3=0)
    (hr : r.Prime) (hs : s.Prime) (h2 : 2 < r) (hrs : r < s) (hprod : r*s < n)
    (hp : (n-(r+s-1)).Prime) (hq : (2*(r+s-1)+1).Prime) :
    5 ≤ r ∧ (r+s)%3 = 0 ∧ 5*(2*(r+s-1)+1) ≤ 2*n+43 := by
  let t := r+s-1
  have he : t+1 = r+s := by dsimp [t]; omega
  change (n-t).Prime at hp
  change (2*t+1).Prime at hq
  have h3s := Nat.mul_le_mul_right s (show 3 ≤ r by omega)
  have hp3 : ¬ 3 ∣ n-t := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have hq3 : ¬ 3 ∣ 2*t+1 := fun h => ((Nat.dvd_prime hq).mp h).elim (by omega) (by omega)
  have hn' := Nat.mod_add_div n 3
  have ht' := Nat.mod_add_div t 3
  have hrem : t%3 = 2 := by
    by_contra! hh
    by_cases h0 : t%3=0
    · exact hp3 ⟨n/3-t/3, by omega⟩
    · exact hq3 ⟨2*(t/3)+1, by omega⟩
  have hsum : (r+s)%3 = 0 := by omega
  have hr3 : r ≠ 3 := by
    rintro rfl
    have hd : 3 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hs).mp hd with h | h <;> omega
  obtain ⟨i,hi⟩ := hr.odd_of_ne_two (by omega)
  have h5 : 5 ≤ r := by omega
  have h5' : 5 ≤ s := by omega
  refine ⟨h5, hsum, ?_⟩
  have hb : 5*(r+s) ≤ r*s+25 := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h5
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h5'
    rw [hu,hv]
    nlinarith [Nat.zero_le (u*v)]
  omega

set_option maxRecDepth 12000 in
theorem attained : let n := 4146; let r := 5; let s := 829
    n%6=0 ∧ ¬(n-1).Prime ∧ r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
    (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime ∧ 5*(2*(r+s-1)+1) = 2*n+43 := by
  decide +kernel

/-- An offset is admissible exactly when it can be the sole prime-producing
offset in any prescribed finite window, at arbitrarily large even inputs. -/
theorem isolated_iff {t B : ℕ} (htB : t ≤ B) :
    (t = 1 ∨ admissible t) ↔
      ∀ L : ℕ, ∃ n : ℕ, L < n ∧ Even n ∧ realizes n t ∧
        ∀ k ≤ B, k ≠ t → ¬ (n-k).Prime := by
  constructor
  · intro h L
    obtain ⟨A, hA, ho⟩ : ∃ A : ℕ, (∀ n > A, (n-t).Prime → realizes n t) ∧ Odd t := by
      rcases h with rfl | ht
      · exact ⟨0, fun _ _ hp => ⟨hp, Or.inl rfl⟩, by decide⟩
      · obtain ⟨r,s,hr,hs,h2,hrs,he,hq⟩ := ht
        exact ⟨r*s, fun _ hn hp => ⟨hp, Or.inr ⟨r,s,hr,hs,h2,hrs,hn,he,hq⟩⟩,
          admissible_odd ⟨r,s,hr,hs,h2,hrs,he,hq⟩⟩
    obtain ⟨p,hp,hl,hothers⟩ := SunIsolation.exists_isolated_prime B t (A+L) htB
    have hop := hp.odd_of_ne_two (by omega)
    exact ⟨p+t, by omega, hop.add_odd ho, hA _ (by omega) (by simpa using hp), hothers⟩
  · intro h
    obtain ⟨n,_,_,hp,_⟩ := h 0
    rcases hp.2 with h1 | ⟨r,s,hr,hs,h2,hrs,_,he,hq⟩
    · exact Or.inl h1
    · exact Or.inr ⟨r,s,hr,hs,h2,hrs,he,hq⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem large_least_factor : admissible 4855635 ∧
    ∀ r s : ℕ, r.Prime → s.Prime → 2 < r → r < s → 4855635 = r+s-1 → 503 ≤ r := by
  constructor
  · exact ⟨503,4855133,by norm_num,by norm_num,by decide,by decide,rfl,by norm_num⟩
  · intro r s hr hs _ _ he
    by_contra! hsmall
    let m := 262597835771978962962092293980300422317526493090
    have hd : ∀ r ∈ Finset.range 503, r.Prime →
        1 < (4855636-r).gcd m ∧ (4855636-r).gcd m < 4855636-r := by decide +kernel
    have g := hd r (Finset.mem_range.mpr hsmall) hr
    rw [show 4855636-r = s by omega] at g
    rcases (Nat.dvd_prime hs).mp (Nat.gcd_dvd_left s m) with h | h <;> omega

#print axioms isolated_iff
#print axioms multiple_of_three
#print axioms attained
#print axioms large_least_factor

/-- Uniform coverage by the r=5 branch, even allowing the n-1 shortcut,
would force unbounded prime pairs s, 2s+9. -/
theorem fixed_five_forces_pairs (N : ℕ)
    (cover : ∀ n > N, Even n → (n-1).Prime ∨
      ∃ s : ℕ, s.Prime ∧ (2*s+9).Prime ∧ (n-(s+4)).Prime) :
    ∀ B : ℕ, ∃ s > B, s.Prime ∧ (2*s+9).Prime := by
  intro B
  obtain ⟨M,a,hM,h⟩ := composite_blocks (B+4) 1
  let n := M*(N+1)+a
  have hn : N < n := by
    have h0 := Nat.mul_le_mul_right (N+1) hM
    dsimp [n]
    omega
  have hrep (t : ℕ) (ht : t≤B+4) : Even n ∧ ¬ (n-t).Prime := by
    simpa [n] using h (N+1) 0 t (by decide) ht
  have h1 := hrep 1 (by omega)
  obtain ⟨s,hs,hq,hp⟩ := (cover n hn h1.1).resolve_left h1.2
  refine ⟨s, ?_, hs,hq⟩
  by_contra! hsmall
  exact (hrep (s+4) (by omega)).2 hp

/-- For every cutoff at least 4855635, the prime-producing offset can be
isolated although all its Goldbach decompositions have smaller prime at least 503. -/
theorem isolated_large_least_factor {B : ℕ} (hB : 4855635 ≤ B) (L : ℕ) :
    ∃ n : ℕ, L<n ∧ Even n ∧ realizes n 4855635 ∧
      (∀ k ≤ B, k ≠ 4855635 → ¬ (n-k).Prime) ∧
      (∀ r s : ℕ, r.Prime → s.Prime → 2<r → r<s → (r+s-1)≤B →
        (n-(r+s-1)).Prime → 503≤r) := by
  obtain ⟨n,hn,he,hw,hex⟩ := (isolated_iff hB).mp (Or.inr large_least_factor.1) L
  refine ⟨n,hn,he,hw,hex,?_⟩
  intro r s hr hs h2 hrs hsmall hp
  by_cases ht : r+s-1 = 4855635
  · exact large_least_factor.2 r s hr hs h2 hrs ht.symm
  · exact (hex _ hsmall ht hp).elim

#print axioms fixed_five_forces_pairs
#print axioms isolated_large_least_factor

end SunOffsets
