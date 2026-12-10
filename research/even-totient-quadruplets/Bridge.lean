import Mathlib

/-! Transport between positive splits and the odd-part witnesses in the upstream reduction. -/
namespace QuadCover

def primesAt (t : ℕ) : Prop :=
  (30*t+11).Prime ∧ (30*t+13).Prime ∧ (30*t+17).Prime ∧ (30*t+19).Prime

def hasSplit (n : ℕ) : Prop :=
  ∃ x y t : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ 3*x.totient+y.totient=30*t+12 ∧ primesAt t

def oddParts (n : ℕ) : Prop :=
  ∃ u v i j : ℕ, Odd u ∧ Odd v ∧ (i=0 ↔ j=0) ∧ 2^i*u + 2^j*v = n ∧
    ∃ t : ℕ, 3*(2^(i-1)*u.totient) + 2^(j-1)*v.totient=30*t+12 ∧ primesAt t

-- Source: @Alewawa, OeisA236511.conjecture.R1.H2.R1, totient_pow_two_mul.
theorem totient_dyadic {u : ℕ} (hu : Odd u) (i : ℕ) :
    (2^i*u).totient = 2^(i-1)*u.totient := by
  cases i with
  | zero => simp
  | succ e =>
    have hc : (2:ℕ).Coprime u :=
      (Nat.coprime_or_dvd_of_prime Nat.prime_two u).resolve_right hu.not_two_dvd_nat
    rw [Nat.totient_mul (hc.pow_left _), Nat.totient_prime_pow_succ Nat.prime_two]
    simp

private theorem mod_two {u : ℕ} (hu : Odd u) (i : ℕ) :
    (2^i*u)%2 = if i=0 then 1 else 0 := by
  cases i with
  | zero => simp [Nat.odd_iff.mp hu]
  | succ e => simp [pow_succ, Nat.mul_mod]

theorem to_oddParts {n : ℕ} (hn : Even n) (h : hasSplit n) : oddParts n := by
  obtain ⟨x,y,t,hx,hy,hs,hq,hp⟩ := h
  obtain ⟨i,u,hu,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  obtain ⟨j,v,hv,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hy.ne'
  refine ⟨u,v,i,j,hu,hv,?_,hs,t,?_,hp⟩
  · have hpar := congrArg (fun k : ℕ => k%2) hs
    change (2^i*u+2^j*v)%2 = n%2 at hpar
    rw [Nat.add_mod, mod_two hu, mod_two hv, Nat.even_iff.mp hn] at hpar
    split at hpar <;> split at hpar <;> simp_all
  · simpa only [totient_dyadic hu,totient_dyadic hv] using hq

theorem of_oddParts {n : ℕ} (h : oddParts n) : hasSplit n := by
  obtain ⟨u,v,i,j,hu,hv,_,hs,t,hq,hp⟩ := h
  refine ⟨2^i*u,2^j*v,t,Nat.mul_pos (by positivity) hu.pos,
    Nat.mul_pos (by positivity) hv.pos,hs,?_,hp⟩
  simpa only [totient_dyadic hu,totient_dyadic hv] using hq

end QuadCover

#print axioms QuadCover.to_oddParts
#print axioms QuadCover.of_oddParts
