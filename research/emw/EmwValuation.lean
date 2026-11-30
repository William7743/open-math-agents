import Mathlib

/-! A trace-gap certificate for the radicand 4099215 in section 3 of
Andreas Reinhart, A counterexample to the Pellian equation conjecture of Mordell.
https://imsc.uni-graz.at/reinhart/mordell.pdf -/
namespace EmwTrace

def coeff (t : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let (u,v) := coeff t n
    (u*t + v*(t^2-1), u + v*t)

theorem coeff_spec {d : ℤ} (a : Pell.Solution₁ d) (n : ℕ) :
    (a^n).x = (coeff a.x n).1 ∧ (a^n).y = (coeff a.x n).2*a.y := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    simp only [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, coeff, ih.1, ih.2]
    constructor
    · linear_combination (coeff a.x n).2 * a.prop_y
    · ring

theorem coeff_nonneg {t : ℤ} (ht : 1 ≤ t) (n : ℕ) :
    0 ≤ (coeff t n).1 ∧ 0 ≤ (coeff t n).2 := by
  have ht' : 0 ≤ t := by omega
  have ht'' : 0 ≤ t^2-1 := by nlinarith
  induction n with
  | zero => norm_num [coeff]
  | succ n ih =>
    exact ⟨add_nonneg (mul_nonneg ih.1 ht') (mul_nonneg ih.2 ht''),
      add_nonneg ih.1 (mul_nonneg ih.2 ht')⟩

theorem coeff_mono {s t : ℤ} (hs : 1 ≤ s) (hst : s ≤ t) (n : ℕ) :
    (coeff s n).1 ≤ (coeff t n).1 ∧ (coeff s n).2 ≤ (coeff t n).2 := by
  have ht : 1 ≤ t := hs.trans hst
  have hs' : 0 ≤ s := by omega
  have ht' : 0 ≤ t := by omega
  have ht'' : 0 ≤ t^2-1 := by nlinarith
  have hst' : s^2-1 ≤ t^2-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ s+t by omega)]
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    have hn := coeff_nonneg hs n
    exact ⟨add_le_add (mul_le_mul ih.1 hst hs' (coeff_nonneg ht n).1)
        (mul_le_mul ih.2 hst' (by nlinarith) (coeff_nonneg ht n).2),
      add_le_add ih.1 (mul_le_mul ih.2 hst hs' (coeff_nonneg ht n).2)⟩

theorem coeff_lower {base t : ℤ} (hbase : 1 ≤ base) (ht : base ≤ t) (n : ℕ) :
    base^n ≤ (coeff t n).1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    have hn := coeff_nonneg (hbase.trans ht) n
    have h := mul_le_mul ih ht (show 0 ≤ base by omega) hn.1
    have h' : 0 ≤ (coeff t n).2*(t^2-1) := mul_nonneg hn.2 (by nlinarith)
    simpa only [coeff, pow_succ] using h.trans (le_add_of_nonneg_right h')

theorem fundamental_of_gaps {d : ℤ} (b : Pell.Solution₁ d)
    (hx : 1 < b.x) (hy : 0 < b.y) (base : ℤ) (hbase : 1 ≤ base) (bound : ℕ) (hb : b.x < base^bound)
    (lower : ∀ a : Pell.Solution₁ d, Pell.IsFundamental a → base ≤ a.x)
    (gap : ∀ n, 2 ≤ n → n < bound → ∃ t : ℤ, 1 ≤ t ∧
      (coeff t n).1 < b.x ∧ b.x < (coeff (t+1) n).1) :
    Pell.IsFundamental b := by
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hx) (Pell.Solution₁.d_nonsquare_of_one_lt_x hx)
  obtain ⟨n, hn⟩ := ha.eq_pow_of_nonneg (show 0 < b.x by omega) hy.le
  have htrace : b.x = (coeff a.x n).1 := hn ▸ (coeff_spec a n).1
  have hnB : n < bound := by
    by_contra! h
    have hpow : base^bound ≤ base^n := pow_le_pow_right₀ hbase h
    have hl := coeff_lower hbase (lower a ha) n
    omega
  by_cases h : 2 ≤ n
  · obtain ⟨t, ht, hlo, hhi⟩ := gap n h hnB
    have hap := ha.1
    by_cases hat : a.x ≤ t
    · have hm := (coeff_mono (show 1 ≤ a.x by omega) hat n).1
      omega
    · have hm := (coeff_mono (show 1 ≤ t+1 by omega) (show t+1 ≤ a.x by omega) n).1
      omega
  · have h0 : n ≠ 0 := by
      rintro rfl
      simp [coeff] at htrace
      omega
    have h1 : n = 1 := by omega
    simpa [hn, h1] using ha

def exampleX : ℤ := 179784248540261720933717275307349853452493807225709008240438748235173454612609215996568096528066597886608903086961202826693607419247563810009098615761060747707904512388295534181151738333885074597018691093195456596933456700435124
def exampleY : ℤ := 88797612801324763663461176430433623945738065366142957025775077607213519113867213685157937417087578913686280667664485149887151164667163604752315683478467408748036619796833159898856304466263945231456913593944419084835966054145
def exampleSolution : Pell.Solution₁ 4099215 :=
  Pell.Solution₁.mk exampleX exampleY (by decide +kernel)
theorem exampleFundamental : Pell.IsFundamental exampleSolution := by
  apply fundamental_of_gaps exampleSolution (by decide +kernel) (by decide +kernel)
    2025 (by norm_num) 69 (by decide +kernel)
  · intro a ha
    have hy : 1 ≤ a.y := by have := ha.2.1; omega
    have hy2 : 1 ≤ a.y^2 := by nlinarith [sq_nonneg (a.y-1)]
    have hx : 0 < a.x := ha.x_pos
    by_contra! h
    have hm : 0 ≤ (2024-a.x)*(2024+a.x) := mul_nonneg (by omega) (by omega)
    nlinarith [a.prop_x]
  · intro n hn hb
    interval_cases n
    · exact ⟨299820153208770908444025351159652218334785350417167033036779988054336140896392668085957246963582653436241435475553, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨3555471616090665741593896376050058326880969793839973969062867912624853837107, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨387182226612205759991700630148257829922360125050664214849, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨1622281932006921349759854026538812758748886873, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨42163204432838508708301361148915010273, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨161041871640328373899154263120398, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨13913702357967230858304710950, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨9614921471251563068723135, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨28480536617196324780345, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨243141585224621565765, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨4591470594092839701, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨159683814831868128, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨8973345854259947, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨740210849949026, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨83407740521990, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨12150781692032, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨2192592241075, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨473794582292, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨119332595331, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨34273590697, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨11025914593, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨3914710409, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨1515168405, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨632705004, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨282563103, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨133955921, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨66982631, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨35133474, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨19238124, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨10951638, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨6457853, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨3931875, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨2464830, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨1586951, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨1047041, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨706522, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨486720, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨341769, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨244266, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨177464, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨130907, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨97941, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨74249, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨56985, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨44242, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨34720, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨27524, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨22027, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨17786, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨14482, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨11886, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨9828, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨8184, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨6860, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨5787, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨4911, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨4191, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨3596, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨3101, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨2687, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨2340, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨2046, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨1796, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨1584, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨1402, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨1245, by decide +kernel, by decide +kernel, by decide +kernel⟩
    · exact ⟨1110, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem exampleDiv : (701 : ℤ) ∣ exampleSolution.x := by decide +kernel
theorem exampleNotDiv : ¬ (701^2 : ℤ) ∣ exampleSolution.x := by decide +kernel
#print axioms exampleFundamental
#print axioms exampleDiv
#print axioms exampleNotDiv

/-- Every fundamental solution at this radicand has a prime factor of multiplicity one. -/
theorem fails_powerful {a : Pell.Solution₁ (4099215 : ℤ)} (ha : Pell.IsFundamental a) :
    ¬ (∀ p ∈ a.x.toNat.primeFactors, p^2 ∣ a.x.toNat) := by
  have he := ha.subsingleton exampleFundamental
  subst a
  have hx : (exampleSolution.x.toNat : ℤ) = exampleSolution.x :=
    Int.toNat_of_nonneg exampleFundamental.x_pos.le
  have hd : 701 ∣ exampleSolution.x.toNat := by
    exact_mod_cast (hx.symm ▸ exampleDiv : (701:ℤ) ∣ (exampleSolution.x.toNat:ℤ))
  intro hp
  have h := hp 701 (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, by have := exampleFundamental.x_pos; omega⟩)
  apply exampleNotDiv
  rw [← hx]
  exact_mod_cast h

#print axioms fails_powerful
end EmwTrace

