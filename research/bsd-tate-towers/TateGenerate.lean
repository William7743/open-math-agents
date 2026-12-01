import TateScalar

open scoped BigOperators

namespace TateGenerate

open TateEval

/-- Finite generation from a finite quotient by two, using compatible partial sums. -/
theorem module_finite (A : Type*) [AddCommGroup A]
    [Finite (towers A ⧸ (nsmulAddMonoidHom (α := towers A) 2).range)] :
    Module.Finite ℤ_[2] (towers A) := by
  classical
  let T := towers A
  let H := (nsmulAddMonoidHom (α := T) 2).range
  let Q := T ⧸ H
  let : Fintype Q := Fintype.ofFinite Q
  let π : T →+ Q := QuotientAddGroup.mk' H
  have hπ : Function.Surjective π := QuotientAddGroup.mk'_surjective H
  let rep : Q → T := Function.surjInv hπ
  have hrep (q : Q) : π (rep q) = q := Function.surjInv_eq hπ q
  have hsplit (t : T) : ∃ u : T, t = rep (π t) + (2 : ℕ) • u := by
    have hker : t - rep (π t) ∈ π.ker := by
      show π (t - rep (π t)) = 0
      rw [map_sub, hrep, sub_self]
    have hrange : t - rep (π t) ∈ H := by
      change t - rep (π t) ∈ (QuotientAddGroup.mk' H).ker at hker
      rwa [QuotientAddGroup.ker_mk'] at hker
    obtain ⟨u, hu⟩ := hrange
    change (2 : ℕ) • u = t - rep (π t) at hu
    exact ⟨u, by rw [hu, add_comm (rep (π t)), sub_add_cancel]⟩
  choose half hhalf using hsplit
  refine ⟨⟨Finset.univ.image rep, top_unique ?_⟩⟩
  intro t _
  let remaining : ℕ → T := Nat.rec t (fun _ u => half u)
  let digit (k : ℕ) : Q := π (remaining k)
  have hstep (k : ℕ) : remaining k = rep (digit k) + (2 : ℕ) • remaining (k + 1) :=
    hhalf (remaining k)
  let weight (q : Q) (k : ℕ) : ℤ := if q = digit k then (2 : ℤ) ^ k else 0
  let approx (q : Q) (n : ℕ) : ℤ := ∑ k ∈ Finset.range n, weight q k
  have hdiv (q : Q) (n : ℕ) : (2 : ℤ) ^ n ∣ approx q (n + 1) - approx q n := by
    simp only [approx, Finset.sum_range_succ, add_sub_cancel_left, weight]
    split <;> simp
  let coeff (q : Q) : ℤ_[2] :=
    PadicInt.ofIntSeq (approx q) (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (approx q) 2 (hdiv q))
  have hcoeff (q : Q) (n : ℕ) :
      PadicInt.toZModPow n (coeff q) = (approx q n : ZMod (2 ^ n)) :=
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (approx q) 2 (hdiv q) n
  have hweight (n : ℕ) : (∑ q, weight q n • rep q) = (2 ^ n : ℕ) • rep (digit n) := by
    rw [Finset.sum_eq_single (digit n)]
    · have hcast : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by simp
      simp only [weight, if_pos rfl, ← hcast, natCast_zsmul]
    · intro q _ hne
      simp [weight, hne]
    · simp
  have hsum (n : ℕ) : t = (∑ q, approx q n • rep q) + (2 ^ n : ℕ) • remaining n := by
    induction n with
    | zero => simp [approx, remaining]
    | succ n ih =>
      have hadd : (∑ q, approx q (n + 1) • rep q) =
          (∑ q, approx q n • rep q) + (2 ^ n : ℕ) • rep (digit n) := by
        simp only [approx, Finset.sum_range_succ, add_zsmul, Finset.sum_add_distrib]
        rw [hweight]
      calc
        t = (∑ q, approx q n • rep q) + (2 ^ n : ℕ) • remaining n := ih
        _ = (∑ q, approx q n • rep q) +
            (2 ^ n : ℕ) • (rep (digit n) + (2 : ℕ) • remaining (n + 1)) := by rw [← hstep]
        _ = (∑ q, approx q (n + 1) • rep q) + (2 ^ (n + 1) : ℕ) • remaining (n + 1) := by
          rw [hadd, smul_add, pow_succ, mul_smul, add_assoc]
  have hresult : (∑ q, coeff q • rep q) = t := by
    apply Subtype.ext
    funext n
    change eval A n (∑ q, coeff q • rep q) = eval A n t
    conv_rhs => rw [hsum n]
    rw [map_add, map_nsmul, map_sum, map_sum]
    have hzero : (2 ^ n : ℕ) • eval A n (remaining n) = 0 := by
      simpa [eval] using (eval_smul_shift (remaining n) 0 n).trans (remaining n).property.1
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro q _
    rw [map_zsmul]
    exact TateScalar.smul_coord_of_int (coeff q) (rep q) n (approx q n) (hcoeff q n)
  rw [← hresult]
  exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_image_of_mem rep (Finset.mem_univ q)))

end TateGenerate

#print axioms TateGenerate.module_finite
