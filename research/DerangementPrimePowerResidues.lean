import OMAReductions.R_oeis_a000166_R1
import Mathlib

namespace DerLocal

lemma image_prime_sq (k : ℕ) (hk : k.Prime) (x : ℤ) :
    (∃ y : ℤ, y ^ k ≡ x [ZMOD ((k : ℤ) ^ 2)]) ↔
      x ^ k ≡ x [ZMOD ((k : ℤ) ^ 2)] := by
  constructor
  · rintro ⟨y, hy⟩
    let : Fact k.Prime := ⟨hk⟩
    have fermat : y ^ k ≡ y [ZMOD (k : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ k).mp
      simpa only [Int.cast_pow] using ZMod.pow_card (y : ZMod k)
    have hxy : (k : ℤ) ∣ y - x := by
      have hy' : y ^ k ≡ x [ZMOD (k : ℤ)] :=
        hy.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))
      exact (hy'.symm.trans fermat).dvd
    have hlift : x ^ k ≡ y ^ k [ZMOD ((k : ℤ) ^ 2)] := by
      apply Int.modEq_iff_dvd.mpr
      rw [← geom_sum₂_mul y x k, pow_two]
      exact mul_dvd_mul (dvd_geom_sum₂_self hxy) hxy
    exact hlift.trans hy
  · intro h
    exact ⟨x, h⟩

/-- Signed recurrence with reduction at every multiplication. -/
def residue (m : ℕ) : ℕ → ℤ
  | 0 => 1 % (m : ℤ)
  | n+1 => (1 - ((n+1 : ℕ) : ℤ) * residue m n) % (m : ℤ)

theorem residue_correct (m n : ℕ) :
    residue m n ≡ (-1 : ℤ)^n * numDerangements n [ZMOD (m : ℤ)] := by
  induction n with
  | zero => simp [residue, numDerangements, Int.ModEq]
  | succ n ih =>
    rw [A000166.signedDerangements_succ]
    change ((1 - ((n+1 : ℕ) : ℤ) * residue m n) % (m : ℤ)) % (m : ℤ) = _
    rw [Int.emod_emod]
    exact (Int.ModEq.refl 1).sub (ih.mul_left _)

/-- For odd prime k, a kth-power residue can be recognized by a single
fixed-point test at the reduced index. Both directions concern the local
congruence, so passing it alone makes no assertion of an integer kth power. -/
theorem local_iff (k n : ℕ) (hk : k.Prime) (ho : Odd k) :
    (∃ y : ℤ, y^k ≡ (numDerangements n : ℤ) [ZMOD ((k^2 : ℕ) : ℤ)]) ↔
      let x := residue (k^2) (n % (k^2))
      x^k ≡ x [ZMOD ((k^2 : ℕ) : ℤ)] := by
  let s : ℤ := (-1)^n
  have hsk : s^k = s := by
    dsimp [s]
    rw [← pow_mul, Nat.mul_comm, pow_mul, ho.neg_one_pow]
  have hss : s*s = 1 := by
    dsimp [s]
    rw [← mul_pow]
    simp
  have hr := (A000166.signed_mod_reduce (k^2) n).trans (residue_correct (k^2) (n%(k^2))).symm
  have image := image_prime_sq k hk (residue (k^2) (n%(k^2)))
  rw [← Nat.cast_pow] at image
  rw [← image]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨s*y, ?_⟩
    rw [mul_pow,hsk]
    exact (hy.mul_left s).trans hr
  · rintro ⟨y, hy⟩
    refine ⟨s*y, ?_⟩
    rw [mul_pow,hsk]
    have h := (hy.trans hr.symm).mul_left s
    change s*y^k ≡ s*(s*(numDerangements n : ℤ)) [ZMOD _] at h
    rwa [← mul_assoc,hss,one_mul] at h

theorem local_3_table (n : ℕ) :
    (∃ y : ℤ, y^3 ≡ (numDerangements n : ℤ) [ZMOD 9]) ↔ n % 9 ∈ ([0, 1, 2, 4, 5, 7, 8] : List ℕ) := by
  have table : ∀ r : Fin 9,
      ((residue 9 r.val)^3 ≡ residue 9 r.val [ZMOD 9]) ↔ r.val ∈ ([0, 1, 2, 4, 5, 7, 8] : List ℕ) := by decide
  exact (local_iff 3 n (by decide) (by decide)).trans (table ⟨n % 9, Nat.mod_lt _ (by decide)⟩)

theorem local_5_table (n : ℕ) :
    (∃ y : ℤ, y^5 ≡ (numDerangements n : ℤ) [ZMOD 25]) ↔ n % 25 ∈ ([0, 1, 2, 13, 14] : List ℕ) := by
  have table : ∀ r : Fin 25,
      ((residue 25 r.val)^5 ≡ residue 25 r.val [ZMOD 25]) ↔ r.val ∈ ([0, 1, 2, 13, 14] : List ℕ) := by decide
  exact (local_iff 5 n (by decide) (by decide)).trans (table ⟨n % 25, Nat.mod_lt _ (by decide)⟩)

theorem local_7_table (n : ℕ) :
    (∃ y : ℤ, y^7 ≡ (numDerangements n : ℤ) [ZMOD 49]) ↔ n % 49 ∈ ([0, 1, 2, 18, 19, 24, 48] : List ℕ) := by
  have table : ∀ r : Fin 49,
      ((residue 49 r.val)^7 ≡ residue 49 r.val [ZMOD 49]) ↔ r.val ∈ ([0, 1, 2, 18, 19, 24, 48] : List ℕ) := by decide
  exact (local_iff 7 n (by decide) (by decide)).trans (table ⟨n % 49, Nat.mod_lt _ (by decide)⟩)

end DerLocal

#print axioms DerLocal.local_iff
#print axioms DerLocal.local_7_table