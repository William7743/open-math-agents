import Fibers
import OMAReductions.R_OeisA236511_conjecture_R1_H2_R1

/-! The five-center finite band and inverse-totient covering criterion for the even tail. -/

namespace OMA.R_OeisA236511_conjecture_R1_H2_R1_H2_R1

/-- Only these five quadruplet centers are required throughout the first 25,000 even cases. -/
def H1 : Prop := ∀ n : ℕ, 50000 < n → n ≤ 100000 → Even n →
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y=n ∧ ∃ t : ℕ,
    3*x.totient+y.totient=30*t+12 ∧
    (30*t+11).Prime ∧ (30*t+13).Prime ∧ (30*t+17).Prime ∧ (30*t+19).Prime ∧
    30*t+12 ∈ ([34842,55332,67212,69492,79692] : List ℕ)

/-- For each prime quadruplet, assemble the integers it covers from finite inverse totient fibers. -/
def H2 : Prop := ∀ n : ℕ, 100000 < n → Even n →
  let E := fun d : ℕ => d * ∏ p ∈ (Finset.range (d+2)).filter
      (fun p => p.Prime ∧ (p-1) ∣ d), p
  let F := fun d : ℕ => (E d).divisors.filter (fun x => x.totient=d)
  ∃ t : ℕ, let s := 30*t+12
           s ≤ 3*n ∧ (30*t+11).Prime ∧ (30*t+13).Prime ∧
           (30*t+17).Prime ∧ (30*t+19).Prime ∧
           n ∈ (Finset.Icc 1 ((s-1)/3)).biUnion (fun d =>
             ((F d).product ((F (s-3*d)).filter (fun y =>
              9 ∣ y ∨ (y.primeFactors.filter (fun p => p%3=1)).Nonempty))).image
                (fun v => v.1+v.2))

theorem main : H1 → H2 → OMA.R_OeisA236511_conjecture_R1_H2_R1.H2 := by
  intro small tail n hn he
  apply QuadCover.to_oddParts he
  by_cases h : n ≤ 100000
  · obtain ⟨x,y,hx,hy,hs,t,hq,h₁,h₂,h₃,h₄,_⟩ := small n hn h he
    exact ⟨x,y,t,hx,hy,hs,hq,h₁,h₂,h₃,h₄⟩
  · obtain ⟨t,ht,h₁,h₂,h₃,h₄,hm⟩ := tail n (by omega) he
    exact QuadCover.split_iff_cover.mpr ⟨t,ht,⟨h₁,h₂,h₃,h₄⟩,hm⟩

end OMA.R_OeisA236511_conjecture_R1_H2_R1_H2_R1

#print axioms OMA.R_OeisA236511_conjecture_R1_H2_R1_H2_R1.main
