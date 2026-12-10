import OMAStatements.S_oeis_a068192

namespace OMA.S_oeis_a068192

/-- A zero-indexed row together with the product used for the next row. -/
def PrefixRow (n d next : ℕ) : Prop :=
  aSeq n = d ∧ 4 * ∏ i : Fin (n + 1), aSeq i.1 = next

theorem prefix_zero : PrefixRow 0 2 8 := by
  constructor <;> simp [aSeq]

private theorem prefix_prevPrime {f p : ℕ} (hlt : p < f - 1) (hp : p.Prime)
    (hgap : ∀ j ∈ List.range (f - 1 - (p + 1)), ¬ (p + 1 + j).Prime) :
    prevPrime (f - 1) = p := by
  unfold prevPrime
  apply le_antisymm
  · apply csSup_le (show {q : ℕ | q < f - 1 ∧ q.Prime}.Nonempty from ⟨p, hlt, hp⟩)
    rintro q ⟨hqlt, hqp⟩
    by_contra! h
    have hj : q - (p + 1) ∈ List.range (f - 1 - (p + 1)) :=
      List.mem_range.mpr (by omega)
    exact hgap _ hj (by rwa [show p + 1 + (q - (p + 1)) = q by omega])
  · exact le_csSup ⟨f, fun q hq => (show q < f - 1 from hq.1).le.trans
      (Nat.sub_le _ _)⟩ ⟨hlt, hp⟩

/-- Check one factor pair for each integer in the open prime gap. -/
theorem prefix_gap {f p : ℕ} (l : List (ℕ × ℕ))
    (hm : l.map (fun ab => ab.1 * ab.2) =
      (List.range (f - 1 - (p + 1))).map (fun j => p + 1 + j))
    (ha : l.all (fun ab => decide (ab.1 ≠ 1 ∧ ab.2 ≠ 1)) = true) :
    ∀ j ∈ List.range (f - 1 - (p + 1)), ¬ (p + 1 + j).Prime := by
  intro j hj
  have hmj : p + 1 + j ∈ l.map (fun ab => ab.1 * ab.2) := by
    rw [hm]
    exact List.mem_map.mpr ⟨j, hj, rfl⟩
  obtain ⟨⟨a, b⟩, hab, heq⟩ := List.mem_map.mp hmj
  have hn : a ≠ 1 ∧ b ≠ 1 := of_decide_eq_true (List.all_eq_true.mp ha _ hab)
  exact Nat.not_prime_of_mul_eq heq hn.1 hn.2

theorem prefix_step {n d f p a next : ℕ} (hrow : PrefixRow n d f)
    (hlt : p < f - 1) (hp : p.Prime)
    (hgap : ∀ j ∈ List.range (f - 1 - (p + 1)), ¬ (p + 1 + j).Prime)
    (ha : f - p = a) (hn : f * a = next) : PrefixRow (n + 1) a next := by
  have hval : aSeq (n + 1) = a := by
    rw [aSeq, hrow.2, prefix_prevPrime hlt hp hgap, ha]
  refine ⟨hval, ?_⟩
  rw [Fin.prod_univ_castSucc]
  change 4 * ((∏ i : Fin (n + 1), aSeq i.1) * aSeq (n + 1)) = next
  rw [← Nat.mul_assoc, hrow.2, hval, hn]

/-- Modular exponentiation whose recursive calls decrease the exponent by half. -/
def prefixPowMod (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    let r := prefixPowMod m b k (e / 2)
    (r * r * b ^ (e % 2)) % m

private theorem prefixPowMod_spec (m b k e : ℕ) (he : e < 2 ^ k) :
    prefixPowMod m b k e = b ^ e % m := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [prefixPowMod, this]
  | succ k ih =>
    rw [pow_succ] at he
    have hd : e / 2 < 2 ^ k := by omega
    have hdecomp : e / 2 + e / 2 + e % 2 = e := by omega
    rw [prefixPowMod, ih _ hd]
    conv_rhs => rw [← hdecomp, pow_add, pow_add]
    rw [Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2)), Nat.mul_mod (b ^ (e / 2)) (b ^ (e / 2))]
    rw [Nat.mul_mod ((b ^ (e / 2) % m) * (b ^ (e / 2) % m))]


private theorem prefix_zmod_val {p b e k : ℕ} [NeZero p] (he : e < 2 ^ k) :
    ((b : ZMod p) ^ e).val = prefixPowMod p b k e := by
  rw [← Nat.cast_pow, ZMod.val_natCast, prefixPowMod_spec _ _ _ _ he]

private theorem prefix_factor_mem {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (hl : ∀ p ∈ l, Nat.Prime p) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons p l ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hp | hrest
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hl _ (by simp))).mp hp))
    · exact List.mem_cons.mpr (.inr (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)) hrest))

theorem prefix_lucas {p b k : ℕ} (hp : 1 < p) (hk : p - 1 < 2 ^ k)
    (l : List ℕ) (hf : l.prod = p - 1) (hl : ∀ q ∈ l, Nat.Prime q)
    (ha : prefixPowMod p b k (p - 1) = 1)
    (hq : ∀ q ∈ l, prefixPowMod p b k ((p - 1) / q) ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have hone : (1 : ZMod p).val = 1 := ZMod.val_one'' hp.ne'
  apply lucas_primality p (b : ZMod p)
  · apply ZMod.val_injective p
    rwa [prefix_zmod_val hk, hone]
  · intro q hprime hd heq
    have hmem := prefix_factor_mem hprime l hl (by rwa [hf])
    have hquot := (Nat.div_le_self (p - 1) q).trans_lt hk
    exact hq q hmem (by simpa only [prefix_zmod_val hquot, hone] using congrArg ZMod.val heq)

end OMA.S_oeis_a068192
