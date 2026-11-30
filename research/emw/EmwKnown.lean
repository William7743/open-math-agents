import EmwModulo
import EmwGiantGenerated
import EmwDyadicGenerated
import EmwValuation

/-! Section 3 of Andreas Reinhart's paper lists this prime radicand.
https://imsc.uni-graz.at/reinhart/mordell.pdf
The modular argument applies to any positive norm-one witness with the same
residue. From the pinned Mathlib checkout with the companion files present, run
`python EmwKnownGen.py` (requires gmpy2). The generated file has SHA-256
`3c43069560212beec4b147ceca2a946501647949b86f405f3a90a56f3500d3eb`.
Compile EmwValuation, EmwModulo, EmwDyadicGenerated and EmwGiantGenerated with
`lake env lean -o .lake/build/lib/lean/NAME.olean NAME.lean`, substituting
the module name for NAME. Then run `lake env lean EmwKnown.lean`. -/

namespace EmwGiant

theorem no_powerful_fundamental {a : Pell.Solution₁ (39028039587479 : ℤ)}
    (ha : Pell.IsFundamental a) : ¬ (∀ p ∈ a.x.toNat.primeFactors, p^2 ∣ a.x.toNat) := by
  apply EmwLift.fails_powerful_of_witness (d := 39028039587479) (Or.inl (by decide)) _ ha
  refine ⟨x, y, ?_, ?_, ?_⟩
  · simpa only [sq, mul_assoc] using norm
  · have h := x_mod
    omega
  · have h := x_mod
    omega

#print axioms no_powerful_fundamental
end EmwGiant

namespace Emw

private theorem evenOdd {d : ℤ} (a : Pell.Solution₁ d) (h : (4:ℤ) ∣ a.x) (j : ℕ) :
    (8:ℤ) ∣ (a^(2*j)).y ∧ (4:ℤ) ∣ (a^(2*j+1)).x := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h8 : (8:ℤ) ∣ (a*a).y := by
      obtain ⟨t, ht⟩ := h
      exact ⟨t*a.y, by rw [Pell.Solution₁.y_mul, ht]; ring⟩
    rw [show 2*(j+1) = 2*j+2 by omega, show 2*j+2+1 = (2*j+1)+2 by omega,
      pow_add a (2*j) 2, pow_add a (2*j+1) 2, pow_two]
    constructor
    · rw [Pell.Solution₁.y_mul]
      exact dvd_add (dvd_mul_of_dvd_right h8 _) (dvd_mul_of_dvd_left ih.1 _)
    · rw [Pell.Solution₁.x_mul]
      exact dvd_add (dvd_mul_of_dvd_left ih.2 _) (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right ((by decide : (4:ℤ) ∣ 8).trans h8) _) _)

theorem four_or_eight {d : ℤ} {a b : Pell.Solution₁ d} (ha : Pell.IsFundamental a)
    (h4 : (4:ℤ) ∣ a.x) (hx : 0 < b.x) (hy : 0 ≤ b.y) :
    (4:ℤ) ∣ b.x ∨ (8:ℤ) ∣ b.y := by
  obtain ⟨k, hk⟩ := ha.eq_pow_of_nonneg hx hy
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hk, show k = 2*j by omega]
    exact Or.inr (evenOdd a h4 j).1
  · rw [hk, show k = 2*j+1 by omega]
    exact Or.inl (evenOdd a h4 j).2

theorem exception209991 {a : Pell.Solution₁ (209991:ℤ)} (ha : Pell.IsFundamental a) :
    ¬ (4:ℤ) ∣ a.x := by
  let b := Pell.Solution₁.mk (d := 209991)
    73167625974593700828660386030578462174657822217219422323217185183246387699092375684144844032935
    159668271237134731555657000565211906210618646389214219046317967425298022015645831738895036692 (by decide)
  intro h
  exact (four_or_eight (b := b) ha h (by decide) (by decide)).elim (by decide) (by decide)

end Emw

namespace Emw

private theorem exception117477414815 {a : Pell.Solution₁ (117477414815:ℤ)}
    (ha : Pell.IsFundamental a) : ¬ (4:ℤ) ∣ a.x := by
  let X := EmwDyadic.x
  let Y := EmwDyadic.y
  have e : X*X = 1+117477414815*Y*Y := EmwDyadic.norm
  have ex : X%4=1 := EmwDyadic.x_mod
  have ey : Y%8=4 := EmwDyadic.y_mod
  have e' : (X:ℤ)*X = 1+117477414815*(Y:ℤ)*Y := by exact_mod_cast e
  let b := Pell.Solution₁.mk (d := 117477414815) X Y (by rw [sq, e']; ring)
  intro h4
  have hx : 0 < b.x := by change 0 < (X:ℤ); omega
  have hy : 0 ≤ b.y := by exact Int.natCast_nonneg Y
  rcases four_or_eight (b := b) ha h4 hx hy with h | h
  · change (4:ℤ) ∣ (X:ℤ) at h
    have hn : 4 ∣ X := by exact_mod_cast h
    omega
  · change (8:ℤ) ∣ (Y:ℤ) at h
    have hn : 8 ∣ Y := by exact_mod_cast h
    omega

/-- All radicands in section 3 of Reinhart's paper, including the entry
17451248829 for which d divides Y but not y. -/
def tabulated : List ℕ := [46, 430, 1817, 58254, 209991, 1752299, 3124318, 4099215,
  5374184665, 6459560882, 16466394154, 17451248829, 20565608894, 25666082990,
  117477414815, 125854178626, 1004569189366, 1188580642033, 15826129757609,
  18803675974841, 20256129307923, 39028039587479]

theorem excludes_tabulated {d : ℕ} (ht : d ∈ tabulated) (h8 : d%8 = 7)
    {a : Pell.Solution₁ (d:ℤ)} (ha : Pell.IsFundamental a) (h4 : (4:ℤ) ∣ a.x) :
    ¬ (∀ p ∈ a.x.toNat.primeFactors, p^2 ∣ a.x.toNat) := by
  have classification : ∀ k ∈ tabulated, k%8 = 7 →
      k = 209991 ∨ k = 4099215 ∨ k = 117477414815 ∨ k = 39028039587479 := by decide
  rcases classification d ht h8 with rfl | rfl | rfl | rfl
  · exact (exception209991 ha h4).elim
  · exact EmwTrace.fails_powerful ha
  · exact (exception117477414815 ha h4).elim
  · exact EmwGiant.no_powerful_fundamental ha

#print axioms excludes_tabulated
end Emw
