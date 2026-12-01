import OMAReductions.R_Green61_green_61_R1
import GreenTriangle
import GreenLift
import GreenLogLoss

/-! Lossless asymptotic transference between square bases and two-set triangular bases. -/
namespace GreenTransfer
open Filter Finset GreenTriangle
open scoped Pointwise

def TriangularFrontier : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ B C : Finset ℕ,
      TriCover n B C → (n:ℝ)^(1-ε) ≤ (B.card : ℝ)+C.card

theorem exact_frontier : OMA.R_Green61_green_61_R1.H1 ↔ TriangularFrontier := by
  constructor
  · intro h ε he
    filter_upwards [h (ε/2) (by positivity),GreenLogLoss.eventually_rpow_le_of_le_log_mul ε he]
      with n hs hlog B C htri
    obtain ⟨D,hD,hod⟩ := embed n B C htri
    obtain ⟨A,hA,hfull⟩ := GreenLift.exists_square_cover_of_odd n D
      (fun i hi hn ho => mem_add.mp (hod i hi hn ho))
    have hcov : (Icc 1 n).image (·^2) ⊆ A+A := by
      rintro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact mem_add.mpr (hfull i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
    have hcard : A.card ≤ (Nat.log 2 n+1)*(B.card+C.card) :=
      hA.trans (Nat.mul_le_mul_left _ hD)
    have hreal : (A.card : ℝ) ≤ ((Nat.log 2 n+1:ℕ):ℝ)*((B.card+C.card:ℕ):ℝ) := by
      exact_mod_cast hcard
    simpa using hlog (B.card+C.card) ((hs A hcov).trans hreal)
  · intro h ε he
    filter_upwards [h ε he] with n htri A hc
    obtain ⟨B,C,hbc,hh⟩ := project n A (fun i hi hn _ =>
      hc (mem_image.mpr ⟨i,mem_Icc.mpr ⟨hi,hn⟩,rfl⟩))
    exact (htri B C hh).trans (by exact_mod_cast hbc)

end GreenTransfer
#print axioms GreenTransfer.exact_frontier