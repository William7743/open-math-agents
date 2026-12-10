import Bridge
import Envelope
import ThreeTotient

/-! Positive splits at a fixed prime quadruplet center as finite sums of inverse totient fibers. -/

namespace QuadCover
open TotientEnvelope

def admissible (y : ℕ) : Prop :=
  9 ∣ y ∨ (y.primeFactors.filter (fun p => p%3=1)).Nonempty

theorem admissible_iff {y : ℕ} (hy : 0 < y) : admissible y ↔ 3 ∣ y.totient := by
  rw [three_dvd_totient_iff hy]
  simp only [admissible, Finset.Nonempty, Finset.mem_filter, Nat.mem_primeFactors,
    hy.ne', ne_eq, not_false_eq_true, and_true]
  aesop

def valuesAt (s : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((s-1)/3)).biUnion fun d =>
    ((fiber d).product ((fiber (s-3*d)).filter fun y => 9 ∣ y ∨ (y.primeFactors.filter (fun p => p%3=1)).Nonempty)).image (fun v => v.1+v.2)

theorem valuesAt_iff {s n : ℕ} (hs : 3 ∣ s) :
    n ∈ valuesAt s ↔ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ 3*x.totient+y.totient=s := by
  constructor
  · intro h
    obtain ⟨d,hd,hxy⟩ := Finset.mem_biUnion.mp h
    obtain ⟨⟨x,y⟩,hxy,he⟩ := Finset.mem_image.mp hxy
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨hd₁,hd₂⟩ := Finset.mem_Icc.mp hd
    have hsp : 0 < s-3*d := by omega
    obtain ⟨hxp,hxt⟩ := (mem_fiber hd₁).mp hx
    obtain ⟨hyp,hyt⟩ := (mem_fiber hsp).mp (Finset.mem_filter.mp hy).1
    change x.totient = d at hxt
    change y.totient = s-3*d at hyt
    exact ⟨x,y,hxp,hyp,he,by omega⟩
  · rintro ⟨x,y,hx,hy,hxy,he⟩
    have hx' := Nat.totient_pos.mpr hx
    have hy' := Nat.totient_pos.mpr hy
    have hdiv : 3 ∣ y.totient := by omega
    have hdiff : s-3*x.totient = y.totient := by omega
    apply Finset.mem_biUnion.mpr
    refine ⟨x.totient,Finset.mem_Icc.mpr ⟨hx',by omega⟩,Finset.mem_image.mpr ⟨(x,y),?_,hxy⟩⟩
    apply Finset.mem_product.mpr
    rw [hdiff]
    exact ⟨(mem_fiber hx').mpr ⟨hx,rfl⟩,Finset.mem_filter.mpr
      ⟨(mem_fiber hy').mpr ⟨hy,rfl⟩,(admissible_iff hy).mpr hdiv⟩⟩

theorem split_iff_cover {n : ℕ} :
    hasSplit n ↔ ∃ t : ℕ, 30*t+12 ≤ 3*n ∧ primesAt t ∧ n ∈ valuesAt (30*t+12) := by
  constructor
  · rintro ⟨x,y,t,hx,hy,hxy,he,hp⟩
    have hl := Nat.totient_le x
    have hr := Nat.totient_le y
    exact ⟨t,by omega,hp,(valuesAt_iff (by omega)).mpr ⟨x,y,hx,hy,hxy,he⟩⟩
  · rintro ⟨t,_,hp,hm⟩
    obtain ⟨x,y,hx,hy,hxy,he⟩ := (valuesAt_iff (by omega)).mp hm
    exact ⟨x,y,t,hx,hy,hxy,he,hp⟩

end QuadCover

#print axioms QuadCover.admissible_iff
#print axioms QuadCover.split_iff_cover
