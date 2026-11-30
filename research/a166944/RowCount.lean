import FormalConjectures.OEIS.«166944»

/-! Counting odd-indexed nonunit increments after a canonical step. -/

namespace OeisA166944

private def rowDivisor (n : ℕ) : ℕ :=
  if n % 2 = 0 then n else n - 2

private theorem rowRec (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = a n + Nat.gcd (rowDivisor (n + 1)) (a n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [a, rowDivisor]
  split <;> rfl

private def rowAdvance (n : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  let g := Nat.gcd (rowDivisor (n + 1)) (n + s.1)
  (s.1 + (g - 1), s.2 + if 1 < g ∧ (n + 1) % 2 ≠ 0 then 1 else 0)

def rowState (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (3 * r - (r + 2), 0)
  | k + 1 => rowAdvance (r + 2 + k) (rowState r k)

private theorem rowCard_succ (b n : ℕ) (hbn : b ≤ n) :
    (((Finset.Ioc b (n + 1)).filter (fun j => 1 < d j)).filter
      (fun j => j % 2 ≠ 0)).card =
    (((Finset.Ioc b n).filter (fun j => 1 < d j)).filter
      (fun j => j % 2 ≠ 0)).card +
      (if 1 < d (n + 1) ∧ (n + 1) % 2 ≠ 0 then 1 else 0) := by
  have hI : Finset.Ioc b (n + 1) = insert (n + 1) (Finset.Ioc b n) := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  have hn : n + 1 ∉ ((Finset.Ioc b n).filter (fun j => 1 < d j)).filter
      (fun j => j % 2 ≠ 0) := by
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    omega
  rw [hI]
  by_cases hd : 1 < d (n + 1) <;> by_cases ho : (n + 1) % 2 ≠ 0 <;>
    simp only [Finset.filter_insert, hd, ho,
      if_true, if_false, true_and, false_and, Nat.add_zero]
  · rw [if_pos ho, if_pos ho, Finset.card_insert_of_notMem hn]

private theorem rowState_aux (r k : ℕ) (hr : 661 ≤ r)
    (hstart : a (r + 2) = 3 * r) :
    a (r + 2 + k) = (r + 2 + k) + (rowState r k).1 ∧
    (rowState r k).2 =
      (((Finset.Ioc (r + 2) (r + 2 + k)).filter (fun n => 1 < d n)).filter
        (fun n => n % 2 ≠ 0)).card := by
  induction k with
  | zero =>
    constructor
    · simp only [rowState, Nat.add_zero, hstart]
      omega
    · simp [rowState]
  | succ k ih =>
    let n := r + 2 + k
    change a (n + 1) = (n + 1) + (rowAdvance n (rowState r k)).1 ∧
      (rowAdvance n (rowState r k)).2 =
        (((Finset.Ioc (r + 2) (n + 1)).filter (fun n => 1 < d n)).filter
          (fun n => n % 2 ≠ 0)).card
    have hn : 2 ≤ n := by dsimp [n]; omega
    have ha : a n = n + (rowState r k).1 := ih.1
    let g := Nat.gcd (rowDivisor (n + 1)) (n + (rowState r k).1)
    have hnext : a (n + 1) = n + (rowState r k).1 + g := by
      rw [rowRec n (by omega), ha]
    have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
    have hd : d (n + 1) = g := by
      simp only [d, Nat.add_sub_cancel]
      omega
    constructor
    · change a (n + 1) = n + 1 + ((rowState r k).1 + (g - 1))
      omega
    · rw [rowCard_succ _ _ (by dsimp [n]; omega), hd]
      change (rowState r k).2 + (if 1 < g ∧ (n + 1) % 2 ≠ 0 then 1 else 0) = _
      rw [ih.2]

theorem rowState_spec (r k : ℕ) (hr : 661 ≤ r) (hstart : a (r + 2) = 3 * r) :
    (rowState r k).1 = a (r + 2 + k) - (r + 2 + k) ∧
    (rowState r k).2 =
      (((Finset.Ioc (r + 2) (r + 2 + k)).filter (fun n => 1 < d n)).filter
        (fun n => n % 2 ≠ 0)).card := by
  obtain ⟨h₁, h₂⟩ := rowState_aux r k hr hstart
  exact ⟨by omega, h₂⟩

end OeisA166944





