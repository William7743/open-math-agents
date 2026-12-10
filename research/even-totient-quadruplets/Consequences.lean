import Criterion
import PhiGap

/-! A finite set of quadruplets covers a finite set of inputs. The totient
bound additionally controls the size of a quadruplet available at each input. -/
namespace QuadCover

theorem cofinal_centers (h : OMA.R_OeisA236511_conjecture_R1_H2_R1.H2) (T : ℕ) :
    ∃ t > T, primesAt t := by
  let U := (Finset.range (T+1)).biUnion (fun t => valuesAt (30*t+12))
  let n := 2*(U.sup id + 50001)
  have hn : Even n := ⟨U.sup id + 50001, by dsimp [n]; omega⟩
  have hw : oddParts n := h n (by dsimp [n]; omega) hn
  obtain ⟨t,_,hp,hm⟩ := split_iff_cover.mp (of_oddParts hw)
  refine ⟨t,?_,hp⟩
  by_contra! hT
  have hmem : n ∈ U := Finset.mem_biUnion.mpr ⟨t,Finset.mem_range.mpr (by omega),hm⟩
  have hle : n ≤ U.sup id := Finset.le_sup (f:=id) hmem
  dsimp [n] at hle
  omega

private theorem card_primeFactors_le {x n : ℕ} (hx : 0 < x) (hxn : x ≤ n) :
    x.primeFactors.card ≤ Nat.log 2 n := by
  apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr
  calc
    2^x.primeFactors.card = ∏ _ ∈ x.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ x.primeFactors, p :=
      Finset.prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ x := Nat.le_of_dvd hx (Nat.prod_primeFactors_dvd x)
    _ ≤ n := hxn

/-- Every split forces a quadruplet center s at this scale:
n² ≤ 16 (2 floor(log₂ n) + 1) s² and s ≤ 3n. -/
theorem center_size {n : ℕ} (h : hasSplit n) :
    ∃ t : ℕ, primesAt t ∧ 30*t+12 ≤ 3*n ∧
      n^2 ≤ 16*(2*Nat.log 2 n + 1)*(30*t+12)^2 := by
  obtain ⟨x,y,t,hx,hy,hs,ht,hp⟩ := h
  have hx' := Nat.totient_le x
  have hy' := Nat.totient_le y
  refine ⟨t,hp,by omega,?_⟩
  let z := max x y
  have hz : 0 < z := hx.trans_le (le_max_left _ _)
  have hzn : z ≤ n := max_le (by omega) (by omega)
  have hnz : n ≤ 2*z := by have := le_max_left x y; have := le_max_right x y; dsimp [z]; omega
  have hzs : z.totient ≤ 30*t+12 := by
    rcases le_total x y with hxy|hyx
    · rw [show z=y from max_eq_right hxy]; omega
    · rw [show z=x from max_eq_left hyx]; omega
  calc
    n^2 ≤ (2*z)^2 := Nat.pow_le_pow_left hnz _
    _ = 4*z^2 := by ring
    _ ≤ 4*(4*(2*z.primeFactors.card+1)*z.totient^2) :=
      Nat.mul_le_mul_left 4 (PhiGap.sq_le_card_mul_totient_sq z)
    _ ≤ 4*(4*(2*Nat.log 2 n+1)*(30*t+12)^2) := by
      have hcard := card_primeFactors_le hz hzn
      gcongr
    _ = _ := by ring

end QuadCover

#print axioms QuadCover.cofinal_centers
#print axioms QuadCover.center_size
