import Digits
import OMAReductions.R_OeisA160324_conjecture3_R1_H2_R1

/-! Prime powers in the digit sets of dyadic truncations of the three sparse factors. -/

namespace OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1
open OeisA160324

/-- Small multiplicities, including every prime power at most 128. -/
def H1 : Prop := ∀ q : ℕ, 0 < q → q ≤ 128 → ∃ n : ℕ, a n = q

/-- Each larger prime power occurs as a digit in the stable prefix of a finite product. -/
def H2 : Prop := ∀ p e : ℕ, p.Prime → 0 < e → 128 < p^e →
    ∃ s : ℕ, let L := 2^s
             let b := 2^(2*s+1)
             let M := (∑ x ∈ Finset.range L, b^(x^2)) *
                      (∑ y ∈ Finset.range L, b^(OeisA160324.pentagonal y)) *
                      (∑ z ∈ Finset.range L, b^(hexagonal z))
             p^e ∈ (Finset.range ((L-1)^2)).image (fun n => M / b^n % b)

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture3_R1_H2_R1.H1 := by
  intro small large p e hp he
  by_cases h : p^e ≤ 128
  · exact small (p^e) (pow_pos hp.pos _) h
  · obtain ⟨s,hs⟩ := large p e hp he (by omega)
    obtain ⟨n,hn,hd⟩ := Finset.mem_image.mp hs
    exact ⟨n,(PolygonalDigits.stable_prefix s n (Finset.mem_range.mp hn)).symm.trans hd⟩

end OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1

#print axioms OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1.main

