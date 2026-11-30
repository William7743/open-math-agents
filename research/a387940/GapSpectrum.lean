import GapFirst
import GapClassification
import GapUnit
import GapDensity

/-! Least squarefree semiprime witnesses and recurring offsets on a fixed progression. -/
namespace GapSpectrum

def value (n t : ℕ) := t*(2*n+t)
def Valid (n t : ℕ) := Squarefree (value n t) ∧ (value n t).IsSemiprime
def First (n t : ℕ) := Valid n t ∧ ∀ s < t, ¬ Valid n s

private theorem increasing (n : ℕ) : StrictMono (value n) := by
  intro s t h
  dsimp [value]
  have h1 := Nat.mul_le_mul_left (2*n) h.le
  have h2 := Nat.mul_self_lt_mul_self h
  nlinarith

/-- The first valid root offset gives exactly the least witness in the OEIS definition. -/
theorem first_iff_least (n t : ℕ) (hn : 0 < n) :
    First n t ↔ IsLeast {k : ℕ | Squarefree k ∧ k.IsSemiprime ∧ IsSquare (n^2+k)} (value n t) := by
  constructor
  · rintro ⟨hval,hmin⟩
    refine ⟨⟨hval.1,hval.2,n+t,by dsimp [value]; ring⟩,?_⟩
    rintro k ⟨hsf,hsp,m,hm⟩
    have heq : m^2 = n^2+k := by rw [hm,pow_two]
    obtain ⟨_,hform,_⟩ := GapClassification.classify_square_witness hn heq hsf hsp
    have hv : Valid n (m-n) := by simpa only [Valid,value,← hform] using And.intro hsf hsp
    have ht : t ≤ m-n := le_of_not_gt fun h => hmin _ h hv
    exact hform ▸ (increasing n).monotone ht
  · intro h
    refine ⟨⟨h.1.1,h.1.2.1⟩,?_⟩
    intro s hs hv
    have hle : value n t ≤ value n s := h.2 ⟨hv.1,hv.2,n+s,by dsimp [value]; ring⟩
    exact (not_lt_of_ge hle) ((increasing n) hs)

/-- For offsets greater than one, this is the exact obstruction to recurring as
the least square-root increment along an arithmetic progression. -/
theorem nonunit_recurs_iff (r M t : ℕ) (hM : 0 < M) (ht : 1 < t) :
    (∀ L : ℕ, ∃ n > L, n ≡ r [MOD M] ∧ First n t) ↔
      t.Prime ∧ (2*r+t).Coprime (2*M) := by
  constructor
  · intro h
    obtain ⟨n,hn,hr,hf⟩ := h (2*M)
    have hval := (GapClassification.squarefree_semiprime_gap_iff
      (by omega : 0<n) (by omega : 0<t)).mp hf.1
    rcases hval with ⟨h1,_⟩ | ⟨hp,hq⟩
    · omega
    have hm := (hr.mul_left' 2).add_right t
    refine ⟨hp,?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← hm.gcd_eq]
    apply Nat.coprime_iff_gcd_eq_one.mp
    exact hq.coprime_iff_not_dvd.mpr (fun hdiv => by
      have := Nat.le_of_dvd (by omega : 0 < 2*M) hdiv
      omega)
  · rintro ⟨hp,hc⟩ L
    obtain ⟨n,hn,hr,hq,avoid⟩ := GapFirst.prescribed_first r M t (L+1) hM hc
    refine ⟨n,by omega,hr,?_,?_⟩
    · exact (GapClassification.squarefree_semiprime_gap_iff (by omega) hp.pos).mpr (Or.inr ⟨hp,hq⟩)
    · exact fun s hs hv => avoid s hs hv.1

private theorem first_one (n : ℕ) :
    First n 1 ↔ Squarefree (2*n+1) ∧ (2*n+1).IsSemiprime := by
  constructor
  · intro h
    simpa only [Valid,value,one_mul] using h.1
  · intro h
    refine ⟨by simpa only [Valid,value,one_mul] using h,?_⟩
    intro s hs hv
    have hz : s=0 := by omega
    subst s
    simpa [value] using hv.2.1

/-- Complete classification, including the direct square at n+1. -/
theorem recurs_iff (r M t : ℕ) (hM : 0 < M) (ht : 0 < t) :
    (∀ L : ℕ, ∃ n > L, n ≡ r [MOD M] ∧ First n t) ↔
      if t = 1 then
        Nat.gcd (2*r+1) (2*M) = 1 ∨ (Nat.gcd (2*r+1) (2*M)).Prime
      else t.Prime ∧ (2*r+t).Coprime (2*M) := by
  by_cases h : t=1
  · subst t
    simp only [if_true,first_one]
    exact GapUnit.cofinal_squarefree_semiprime_iff r M hM
  · simp only [h,if_false]
    exact nonunit_recurs_iff r M t hM (by omega)

/-- Each progression has arbitrarily large prime offsets that each occur
infinitely often as the *first* possible one. -/
theorem unbounded_recurring_offsets (r M B : ℕ) (hM : 0 < M) :
    ∃ t > B, t.Prime ∧ ∀ L : ℕ, ∃ n > L, n ≡ r [MOD M] ∧ First n t := by
  have hd : 2*M ≠ 0 := by positivity
  obtain ⟨a,ha,ha'⟩ := GapDensity.exists_coprime_shift r (2*M) hd
  obtain ⟨p,hp,hprime,he⟩ := Nat.forall_exists_prime_gt_and_modEq (B+2) hd ha
  refine ⟨p,by omega,hprime,(nonunit_recurs_iff r M p hM (by omega)).mpr ⟨hprime,?_⟩⟩
  rw [Nat.add_comm, Nat.coprime_iff_gcd_eq_one, (he.add_right (2*r)).gcd_eq]
  exact ha'

end GapSpectrum

#print axioms GapSpectrum.first_iff_least
#print axioms GapSpectrum.recurs_iff
#print axioms GapSpectrum.unbounded_recurring_offsets