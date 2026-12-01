import LegendreMass

/-! Convert a uniform interval sieve estimate to an upper bound at square endpoints. -/
namespace SieveWindows
open Finset Filter

def count (x H : ℕ) : ℕ := ((Ioc x (x+H)).filter Nat.Prime).card

def LongStarts : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
    ∀ x : ℕ, H ≤ x → (count x H:ℝ) ≤ C*H/Real.log H

def AllStarts : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
    ∀ x : ℕ, (count x H:ℝ) ≤ C*H/Real.log H

theorem all_of_long (h : LongStarts) : AllStarts := by
  obtain ⟨C,hC,hbound⟩ := h
  let D := 2*(Real.log 4+1)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨max C D,lt_of_lt_of_le hC (le_max_left ..),?_⟩
  have ht : Tendsto (fun H : ℕ => 2*(H:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [hbound,ht.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1)),
      eventually_ge_atTop 2] with H hlong hupper hH x
  have hlog : 0 < Real.log (H:ℝ) := Real.log_pos (by exact_mod_cast hH)
  by_cases hx : H ≤ x
  · exact (hlong x hx).trans (by gcongr; exact le_max_left ..)
  have hsmall : count x H ≤ Nat.primeCounting (2*H) := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    apply card_le_card
    intro p hp
    obtain ⟨hi, hprime⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Ioc.mp hi).2; omega),hprime⟩
  have hfloor : ⌊2*(H:ℝ)⌋₊ = 2*H := by
    exact_mod_cast Nat.floor_natCast (2*H)
  rw [hfloor] at hupper
  have hlog' : Real.log (H:ℝ) ≤ Real.log (2*(H:ℝ)) := Real.log_le_log (by positivity) (by linarith)
  calc
    _ ≤ (Nat.primeCounting (2*H):ℝ) := by exact_mod_cast hsmall
    _ ≤ _ := hupper
    _ ≤ (Real.log 4+1)*(2*(H:ℝ))/Real.log H := by gcongr
    _ = D*H/Real.log H := by dsimp [D]; ring
    _ ≤ _ := by gcongr; exact le_max_right ..

theorem square_from_bound {C : ℝ} (hC : 0 < C)
    (hb : ∀ᶠ H : ℕ in atTop, ∀ x : ℕ, H ≤ x → (count x H:ℝ) ≤ C*H/Real.log H) :
    ∀ᶠ k : ℕ in atTop, (LegendreMass.occ k : ℝ) ≤ (3*C)*k/Real.log k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 3] with k hNk hk
  have hlength : 2*k+1 ≤ k^2 := by nlinarith [Nat.mul_self_le_mul_self hk]
  have h := hN (2*k+1) (by omega) (k^2) hlength
  have hcard : LegendreMass.occ k ≤ count (k^2) (2*k+1) := by
    apply card_le_card
    intro n hn
    obtain ⟨hm,hp⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h₁,by nlinarith⟩,hp⟩
  push_cast at h
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hlog : 0 < Real.log (k:ℝ) := Real.log_pos (by linarith)
  have hl : Real.log (k:ℝ) ≤ Real.log (2*(k:ℝ)+1) := Real.log_le_log (by positivity) (by linarith)
  calc
    _ ≤ (count (k^2) (2*k+1):ℝ) := by exact_mod_cast hcard
    _ ≤ _ := h
    _ ≤ C*(3*(k:ℝ))/Real.log k := by gcongr; linarith
    _ = _ := by ring

theorem square_of_long (h : LongStarts) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, (LegendreMass.occ k : ℝ) ≤ C*k/Real.log k := by
  obtain ⟨C,hC,hb⟩ := h
  exact ⟨3*C,by positivity,square_from_bound hC hb⟩

end SieveWindows
#print axioms SieveWindows.all_of_long
#print axioms SieveWindows.square_of_long