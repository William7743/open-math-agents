import OMAReductions.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1

-- Credit: @William7743
/-! Kernel arithmetic certificates for A165141 witness indices 1 through 128. -/

namespace CountCertificate

/-- A prefix of a sparse radix expansion, evaluated without materializing its zero digits. -/
def encode (u : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => encode u b k + b ^ u k

theorem encode_eq_sum (u : ℕ → ℕ) (b L : ℕ) :
    encode u b L = ∑ x ∈ Finset.range L, b ^ u x := by
  induction L with
  | zero => simp [encode]
  | succ k ih => rw [encode, ih, Finset.sum_range_succ]

/-- Published A165141 indices from https://oeis.org/A165141/b165141.txt .
Only the represented values at these indices are certified here. -/
def witness (i : Fin 128) : ℕ := #[3, 9, 1, 6, 16, 36, 50, 37, 66, 82, 167, 121, 162, 236, 226, 276, 302, 446, 478, 532, 457, 586, 677, 521, 666, 852, 976, 877, 1006, 1046, 1277, 1381, 1857, 1556, 1507, 1657, 1832, 1732, 2336, 2299, 2007, 2677, 2326, 2117, 2591, 2502, 2516, 2592, 3106, 3557, 3152, 3971, 3652, 4301, 3421, 4527, 3547, 4917, 4686, 4111, 4587, 4496, 5427, 5461, 6407, 5329, 6571, 6956, 5966, 6802, 6037, 7166, 7012, 6841, 8342, 6641, 7607, 8816, 8507, 9812, 8321, 8332, 10377, 9697, 10736, 10412, 9376, 10041, 10362, 10687, 12056, 10271, 9922, 9816, 12427, 12512, 12771, 10986, 11737, 14696, 14201, 14877, 12392, 16021, 15052, 14416, 13557, 15606, 15657, 17496, 16277, 13876, 14691, 17127, 17587, 17517, 16977, 16691, 18342, 18436, 18112, 18947, 17036, 22272, 18686, 22352, 20931, 23931][i.val]!

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem checked_digits : ∀ i : Fin 128,
    (witness i).sqrt + 2 ≤ 256 ∧
    (encode (fun x => x ^ 2) (2^(2*8+1)) 256 *
      encode (fun y => 3 * (y * (y - 1) / 2) + y) (2^(2*8+1)) 256 *
      encode (fun z => 4 * (z * (z - 1) / 2) + z) (2^(2*8+1)) 256) /
        (2^(2*8+1)) ^ witness i % (2^(2*8+1)) = i.val + 1 := by
  decide +kernel

end CountCertificate

namespace PolygonalWitnesses
open OeisA160324 CountCertificate

theorem small_coverage {q : ℕ} (hq : 0 < q) (hmax : q ≤ 128) :
    ∃ n : ℕ, a n = q := by
  let i : Fin 128 := ⟨q-1,by omega⟩
  obtain ⟨hi,hd⟩ := checked_digits i
  have eqn := OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1.read_count 8 (witness i) hi
  simp only [encode_eq_sum] at hd
  simp only [show (2:ℕ)^8 = 256 by decide, OeisA160324.pentagonal,
    OeisA160324.hexagonal, OeisA160324.polygonalNumber,
    show (5:ℕ)-2 = 3 by decide, show (6:ℕ)-2 = 4 by decide] at eqn
  refine ⟨witness i,eqn.symm.trans ?_⟩
  rw [hd]
  dsimp [i]
  omega

end PolygonalWitnesses

theorem OMA.solution : OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1.H1 := fun _ h hmax => PolygonalWitnesses.small_coverage h hmax
