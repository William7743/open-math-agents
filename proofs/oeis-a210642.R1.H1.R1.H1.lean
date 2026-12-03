import OMAReductions.R_oeis_a210642_R1_H1_R1

-- Credit: @William7743

/-! A finite verification of the even-index witness conjecture for OEIS A210642. -/

namespace EvenFactorialWindow

/-- The witness condition in the even-index conjecture. -/
def Good (n : ℕ) : Prop :=
  ∃ m : ℕ, 1 < m ∧ m < 2 * n ∧
    ∀ k : ℕ, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m])

/-- The residues of n!, (n-1)!, ..., 1!, in that order. -/
private def residues (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let previous := residues m n
    ((n + 1) * previous.headD (1 % m) % m) :: previous

private theorem headD_residues (m n : ℕ) :
    (residues m n).headD (1 % m) = n.factorial % m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [residues, List.headD_cons, ih, Nat.mul_mod_mod, Nat.factorial_succ]

private theorem residues_succ (m n : ℕ) :
    residues m (n + 1) = ((n + 1).factorial % m) :: residues m n := by
  simp only [residues, headD_residues, Nat.mul_mod_mod, Nat.factorial_succ]

private theorem mem_residues {m n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    k.factorial % m ∈ residues m n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [residues_succ]
    rcases eq_or_lt_of_le hkn with h | h
    · subst k
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

private def checkModulus (n m : ℕ) : Bool :=
  decide (1 < m ∧ m < 2 * n) &&
    match residues m n with
    | [] => false
    | r :: earlier => !earlier.contains r

private theorem checkModulus_sound {n m : ℕ} (h : checkModulus n m = true) :
    Good n := by
  cases n with
  | zero => simp [checkModulus] at h
  | succ n =>
    simp only [checkModulus, residues_succ, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    refine ⟨m, h.1.1, h.1.2, ?_⟩
    intro k hk hkn heq
    have hmem := mem_residues (m := m) hk (show k ≤ n by omega)
    change k.factorial % m = (n + 1).factorial % m at heq
    rw [heq] at hmem
    exact h.2 hmem

/-- Check one proposed modulus for each index n, n+2, ... . -/
private def checkWindow (n : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => checkModulus n m && checkWindow (n + 2) ms

private theorem checkWindow_sound {n : ℕ} {ms : List ℕ}
    (h : checkWindow n ms = true) {i : ℕ} (hi : i < ms.length) :
    Good (n + 2 * i) := by
  induction ms generalizing n i with
  | nil => simp at hi
  | cons m ms ih =>
    simp only [checkWindow, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using checkModulus_sound h.1
    | succ i =>
      have hs := ih h.2 (show i < ms.length by simpa using hi)
      rwa [show n + 2 * (i + 1) = n + 2 + 2 * i by omega]

/-- Blocks of 32 candidate moduli for consecutive even indices starting at 8. -/
private def blocks : List (List ℕ) :=
  [[13, 17, 13, 19, 17, 29, 23, 31, 41, 29, 37, 31, 37, 41, 37, 59,
      41, 59, 67, 53, 53, 59, 53, 79, 59, 73, 67, 89, 71, 97, 71, 79],
    [73, 89, 101, 97, 83, 89, 101, 89, 89, 97, 103, 107, 97, 103, 101, 127,
      109, 107, 131, 113, 113, 137, 131, 137, 139, 127, 137, 137, 163, 139, 157, 149],
    [139, 167, 157, 163, 163, 167, 163, 151, 167, 179, 157, 163, 167, 173, 173, 167,
      173, 179, 173, 181, 193, 193, 181, 193, 199, 191, 227, 223, 197, 211, 197, 223],
    [223, 211, 263, 263, 223, 211, 227, 223, 223, 233, 223, 223, 229, 251, 229, 233,
      241, 251, 251, 251, 241, 251, 257, 257, 257, 263, 257, 257, 263, 263, 269, 269],
    [271, 269, 281, 277, 277, 293, 281, 283, 281, 283, 307, 337, 313, 311, 307, 307,
      307, 313, 313, 337, 331, 317, 359, 347, 313, 349, 347, 331, 349, 331, 331, 337],
    [337, 331, 367, 337, 337, 359, 347, 359, 379, 367, 349, 353, 353, 367, 383, 367,
      373, 379, 373, 397, 373, 373, 373, 379, 409, 409, 389, 389, 389, 389, 401, 401],
    [397, 397, 419, 401, 419, 419, 421, 457, 409, 419, 421, 449, 443, 431, 421, 433,
      431, 431, 433, 443, 433, 439, 457, 439, 463, 449, 461, 457, 457, 457, 457, 499],
    [457, 467, 479, 479, 499, 491, 479, 491, 479, 479, 491, 499, 487, 487, 499, 487,
      499, 509, 499, 521, 523, 509, 521, 521, 523, 563, 509, 521, 547, 547, 557, 521],
    [541, 571, 557, 547, 541, 541, 547, 577, 563, 541, 541, 557, 577, 547, 569, 577,
      569, 563, 577, 563, 569, 571, 571, 601, 593, 577, 593, 617, 593, 587, 587, 607],
    [587, 587, 593, 613, 599, 601, 601, 607, 607, 607, 613, 643, 613, 643, 641, 617,
      617, 631, 659, 647, 641, 643, 647, 643, 641, 659, 641, 653, 643, 643, 647, 653],
    [719, 659, 653, 673, 659, 659, 673, 673, 683, 673, 673, 673, 683, 677, 677, 701,
      719, 727, 701, 691, 709, 751, 739, 709, 709, 719, 701, 719, 709, 719, 719, 733],
    [719, 727, 733, 739, 739, 727, 733, 733, 733, 761, 743, 743, 743, 751, 757, 761,
      769, 787, 751, 751, 787, 761, 757, 761, 761, 787, 797, 773, 769, 773, 773, 787],
    [829, 787, 797, 811, 797, 797, 823, 797, 797, 829, 809, 809, 821, 809, 811, 809,
      821, 823, 823, 821, 823, 829, 821, 827, 827, 827, 853, 877, 839, 853, 853, 883],
    [853, 857, 853, 859, 863, 857, 859, 857, 887, 859, 883, 877, 881, 877, 877, 877,
      881, 877, 877, 919, 883, 887, 911, 937, 907, 929, 907, 919, 919, 907, 919, 971],
    [911, 911, 967, 911, 941, 937, 929, 929, 929, 941, 947, 953, 929, 967, 937, 953,
      937, 953, 941, 947, 967, 983, 967, 953, 991, 967, 971, 977, 971, 967, 967, 977],
    [971, 971, 977, 1009, 977, 983, 991, 1031, 1009, 997, 1093, 997, 997, 997, 997, 1009,
      1019, 1021, 1031, 1009, 1009, 1039, 1013, 1019, 1049, 1031, 1031, 1061, 1033, 1033, 1049, 1033]]

private theorem blockLength (i : Fin 16) : (blocks[i.val]!).length = 32 := by
  fin_cases i <;> (as_aux_lemma => decide +kernel)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 10000000 in
private theorem checked (i : Fin 16) : checkWindow (8 + 64 * i.val) (blocks[i.val]!) = true := by
  fin_cases i <;> (as_aux_lemma => decide +kernel)

/-- The even-index witness condition holds through the inclusive bound 1030. -/
theorem h1_through_1030 (n : ℕ) (hn : 7 ≤ n) (hmax : n ≤ 1030) (heven : Even n) :
    ∃ m : ℕ, 1 < m ∧ m < 2 * n ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m]) := by
  obtain ⟨half, hhalf⟩ := heven
  let i : Fin 16 := ⟨(half - 4) / 32, by omega⟩
  have hindex : (half - 4) % 32 < (blocks[i.val]!).length := by
    rw [blockLength]
    omega
  have hgood := checkWindow_sound (checked i) hindex
  change Good (8 + 64 * ((half - 4) / 32) + 2 * ((half - 4) % 32)) at hgood
  rwa [show 8 + 64 * ((half - 4) / 32) + 2 * ((half - 4) % 32) = n by omega] at hgood

theorem h1_through_1024 (n : ℕ) (hn : 7 ≤ n) (hmax : n ≤ 1024) (heven : Even n) :
    ∃ m : ℕ, 1 < m ∧ m < 2 * n ∧
      ∀ k : ℕ, 0 < k → k < n → ¬ (k.factorial ≡ n.factorial [MOD m]) :=
  h1_through_1030 n hn (by omega) heven


end EvenFactorialWindow

theorem OMA.solution : OMA.R_oeis_a210642_R1_H1_R1.H1 := by
  exact EvenFactorialWindow.h1_through_1024
