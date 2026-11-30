import FormalConjectures.OEIS.«166944»

/-! Modulo-three flow for the affine offset of A166944. -/

open scoped BigOperators
namespace RowFlow

def ind (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

theorem step (n c c' g : ℕ) (hg : 0 < g) (hc : c' = c + g - 1)
    (hodd : g % 3 = 0 → n % 2 ≠ 0 → c % 3 = 2)
    (heven : g % 3 = 0 → n % 2 = 0 → c % 3 = 1) :
    ind (n % 2 ≠ 0 ∧ g % 3 = 0) + ind (c % 3 = 2 ∧ g % 3 = 2) +
      ind (c' % 3 = 2) =
      ind (c % 3 = 1 ∧ g % 3 = 2) + ind (c % 3 = 2) := by
  have hmod : c' % 3 = (c % 3 + g % 3 + 2) % 3 := by omega
  by_cases h₀ : g % 3 = 0
  · by_cases hn : n % 2 = 0
    · have h₁ := heven h₀ hn
      simp [ind, hn, h₀, h₁, hmod]
    · have h₂ := hodd h₀ hn
      simp [ind, hn, h₀, h₂, hmod]
  · by_cases h₂ : g % 3 = 2
    · by_cases hc₁ : c % 3 = 1 <;> by_cases hc₂ : c % 3 = 2 <;>
        simp [ind, h₂, hc₁, hc₂] <;> omega
    · have h₁ : g % 3 = 1 := by omega
      have heq : c' % 3 = c % 3 := by omega
      simp [ind, h₁, heq]

theorem window (c g : ℕ → ℕ) (b e : ℕ) (hbe : b ≤ e)
    (h : ∀ n ∈ Finset.Ioc b e, 0 < g n ∧ c n = c (n - 1) + g n - 1 ∧
      (g n % 3 = 0 → n % 2 ≠ 0 → c (n - 1) % 3 = 2) ∧
      (g n % 3 = 0 → n % 2 = 0 → c (n - 1) % 3 = 1)) :
    (∑ n ∈ Finset.Ioc b e, ind (n % 2 ≠ 0 ∧ g n % 3 = 0)) +
      (∑ n ∈ Finset.Ioc b e, ind (c (n - 1) % 3 = 2 ∧ g n % 3 = 2)) +
      ind (c e % 3 = 2) =
      (∑ n ∈ Finset.Ioc b e, ind (c (n - 1) % 3 = 1 ∧ g n % 3 = 2)) +
      ind (c b % 3 = 2) := by
  induction e, hbe using Nat.le_induction with
  | base => simp
  | succ e hbe ih =>
    have hI : Finset.Ioc b (e + 1) = insert (e + 1) (Finset.Ioc b e) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hI] at h ⊢
    have hs := h (e + 1) (Finset.mem_insert_self ..)
    obtain ⟨hg, hc, hodd, heven⟩ := hs
    have hstep := step (e + 1) (c (e + 1 - 1)) (c (e + 1)) (g (e + 1))
      hg hc hodd heven
    simp only [Nat.add_sub_cancel] at hstep
    have hprev := ih (fun n hn => h n (Finset.mem_insert_of_mem hn))
    have hn : e + 1 ∉ Finset.Ioc b e := by simp
    simp only [Finset.sum_insert hn, Nat.add_sub_cancel]
    omega

open OeisA166944

private theorem recurrence {n : ℕ} (hn : 2 ≤ n) :
    a n = a (n - 1) + (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, Nat.add_sub_cancel]
  split <;> rfl

private theorem le_a {n : ℕ} (hn : 2 ≤ n) : n ≤ a n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hd : 0 < (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2) := by
      split <;> omega
    have hp := Nat.gcd_pos_of_pos_left (a (n + 1 - 1)) hd
    have he := recurrence (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at he hp
    omega

def offset (n : ℕ) : ℕ := a n - n

theorem oeis_window (b e : ℕ) (hb : 2 ≤ b) (hbe : b ≤ e) :
    (∑ n ∈ Finset.Ioc b e, ind (n % 2 ≠ 0 ∧ d n % 3 = 0)) +
      (∑ n ∈ Finset.Ioc b e, ind (offset (n - 1) % 3 = 2 ∧ d n % 3 = 2)) +
      ind (offset e % 3 = 2) =
      (∑ n ∈ Finset.Ioc b e, ind (offset (n - 1) % 3 = 1 ∧ d n % 3 = 2)) +
      ind (offset b % 3 = 2) := by
  apply window offset d b e hbe
  intro n hn
  have hbn := (Finset.mem_Ioc.mp hn).1
  let k := if n % 2 = 0 then n else n - 2
  have hrec : a n = a (n - 1) + k.gcd (a (n - 1)) := recurrence (by omega)
  have hd : d n = k.gcd (a (n - 1)) := by
    unfold d
    rw [hrec, Nat.add_sub_cancel_left]
  have hk : 0 < k := by dsimp [k]; split <;> omega
  have hp : 0 < d n := hd ▸ Nat.gcd_pos_of_pos_left (a (n - 1)) hk
  have ha := le_a (n := n - 1) (by omega)
  have hshift : offset n = offset (n - 1) + d n - 1 := by unfold offset; omega
  have hm (h : d n % 3 = 0) : k % 3 = 0 ∧ a (n - 1) % 3 = 0 := by
    rw [hd] at h
    have hh := Nat.dvd_of_mod_eq_zero h
    exact ⟨Nat.mod_eq_zero_of_dvd (hh.trans (Nat.gcd_dvd_left ..)),
      Nat.mod_eq_zero_of_dvd (hh.trans (Nat.gcd_dvd_right ..))⟩
  refine ⟨hp, hshift, ?_, ?_⟩ <;> intro h hnpar <;>
    obtain ⟨h₁, h₂⟩ := hm h <;> simp [k, hnpar] at h₁ <;> unfold offset <;> omega
end RowFlow
