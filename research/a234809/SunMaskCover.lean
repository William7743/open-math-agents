import Mathlib

def sunMaskRow (p s : Nat) : Nat :=
  ((p <<< (s + 4)) >>> (5 * s + 1)) <<< (5 * s + 1)

def sunMaskCover (p : Nat) : List Nat → Nat
  | [] => 0
  | s :: ss => sunMaskRow p s ||| sunMaskCover p ss

theorem sunMaskCover_sound (p : Nat) (ss : List Nat)
    (hp : ∀ x : Nat, x ≤ 1000000 → p.testBit x = true → x.Prime)
    (hs : ∀ s ∈ ss, 5 < s ∧ s.Prime ∧ (2*s+9).Prime)
    (n : Nat) (hn : n ≤ 1000000) (hb : (sunMaskCover p ss).testBit n = true) :
    ∃ s : Nat, 5 < s ∧ s.Prime ∧ 5*s < n ∧ (n-(s+4)).Prime ∧ (2*s+9).Prime := by
  induction ss with
  | nil => simp [sunMaskCover] at hb
  | cons s ss ih =>
    simp only [sunMaskCover, Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with h | h
    · obtain ⟨hgt, hsp, hqp⟩ := hs s (List.mem_cons_self)
      simp only [sunMaskRow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
        Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hcut, _, hbit⟩ := h
      have heq : 5*s+1 + (n-(5*s+1)) = n := by omega
      rw [heq] at hbit
      exact ⟨s, hgt, hsp, by omega, hp _ (by omega) hbit, hqp⟩
    · exact ih (fun t ht => hs t (List.mem_cons_of_mem _ ht)) h

theorem sunMaskSubset (target cover n : Nat) (h : target &&& cover = target)
    (hb : target.testBit n = true) : cover.testBit n = true := by
  have ht := congrArg (fun x : Nat => x.testBit n) h
  simpa only [Nat.testBit_and, hb, Bool.true_and] using ht

#print axioms sunMaskCover_sound
#print axioms sunMaskSubset
