import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

namespace OeisA80101

/-- A prime power that is composite. -/
abbrev CompositePrimePow (x : ℕ) : Prop := IsPrimePow x ∧ ¬ x.Prime

noncomputable abbrev primePowGap (i : ℕ) : Finset ℕ :=
  (Finset.Ioo (Nat.nth Nat.Prime i) (Nat.nth Nat.Prime (i + 1))).filter IsPrimePow

private theorem gapElement_compositePrimePow {i x : ℕ} (hx : x ∈ primePowGap i) :
    CompositePrimePow x := by
  obtain ⟨bounds, hxPow⟩ := Finset.mem_filter.mp hx
  obtain ⟨lo, hi⟩ := Finset.mem_Ioo.mp bounds
  exact ⟨hxPow, fun prime => lo.not_ge (Nat.le_nth_of_lt_nth_succ hi prime)⟩

theorem tail_card_le_two_iff_triple (m : ℕ) :
    (∀ i ≥ m, (primePowGap i).card ≤ 2) ↔
    (∀ x y z : ℕ, Nat.nth Nat.Prime m < x → x < y → y < z →
      CompositePrimePow x → CompositePrimePow y → CompositePrimePow z →
      ∃ q : ℕ, q.Prime ∧ x < q ∧ q < z) := by
  have hInf := Nat.infinite_setOfPred_prime
  constructor
  · intro hcard x y z hmx hxy hyz hx hy hz
    by_contra! hnone
    let n := Nat.count Nat.Prime x
    have hmn : m < n := (Nat.lt_nth_iff_count_lt hInf).mpr hmx
    have hsplit : n - 1 + 1 = n := by omega
    have hlo : Nat.nth Nat.Prime (n - 1) < x :=
      (Nat.lt_nth_iff_count_lt hInf).mp (show n - 1 < n by omega)
    have hhi : z < Nat.nth Nat.Prime n := by
      have hprime : (Nat.nth Nat.Prime n).Prime := Nat.nth_mem_of_infinite hInf n
      have hqx : x < Nat.nth Nat.Prime n := (Nat.le_nth_count hInf x).lt_of_ne
        fun heq => hx.2 (heq.symm ▸ hprime)
      exact (hnone _ hprime hqx).lt_of_ne fun heq => hz.2 (heq.symm ▸ hprime)
    have inGap {t : ℕ} (ht : IsPrimePow t) (hxt : x ≤ t) (htz : t ≤ z) :
        t ∈ primePowGap (n - 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hlo.trans_le hxt,
        htz.trans_lt (hsplit.symm ▸ hhi)⟩, ht⟩
    have hthree := Finset.two_lt_card_iff.mpr ⟨x, y, z, inGap hx.1 le_rfl (by omega),
      inGap hy.1 hxy.le hyz.le, inGap hz.1 (by omega) le_rfl,
      hxy.ne, (hxy.trans hyz).ne, hyz.ne⟩
    exact (hcard (n - 1) (by omega)).not_gt hthree
  · intro hseparate i hmi
    by_contra! hlarge
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hlarge
    have noTriple {x y z : ℕ} (hx : x ∈ primePowGap i) (hy : y ∈ primePowGap i)
        (hz : z ∈ primePowGap i) (hxy : x < y) (hyz : y < z) : False := by
      obtain ⟨lo, _⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hx).1
      obtain ⟨_, hi⟩ := Finset.mem_Ioo.mp (Finset.mem_filter.mp hz).1
      obtain ⟨q, hq, hxq, hqz⟩ := hseparate x y z
        ((Nat.nth_monotone hInf hmi).trans_lt lo) hxy hyz
        (gapElement_compositePrimePow hx) (gapElement_compositePrimePow hy)
        (gapElement_compositePrimePow hz)
      exact (lo.trans hxq).not_ge (Nat.le_nth_of_lt_nth_succ (hqz.trans hi) hq)
    rcases lt_or_gt_of_ne hab with hab | hba <;>
      rcases lt_or_gt_of_ne hac with hac | hca <;>
      rcases lt_or_gt_of_ne hbc with hbc | hcb <;>
      first
      | omega
      | exact noTriple ha hb hc hab hbc
      | exact noTriple ha hc hb hac hcb
      | exact noTriple hb ha hc hba hac
      | exact noTriple hb hc ha hbc hca
      | exact noTriple hc ha hb hca hab
      | exact noTriple hc hb ha hcb hba

private theorem infinite_compositePrimePow : (Set.ofPred CompositePrimePow).Infinite := by
  have hm : StrictMono (fun n : ℕ => (2 : ℕ) ^ (n + 2)) :=
    fun _ _ h => Nat.pow_lt_pow_right (by decide) (Nat.add_lt_add_right h 2)
  apply (Set.infinite_range_of_injective hm.injective).mono
  rintro _ ⟨n, rfl⟩
  exact ⟨(isPrimePow_nat_iff _).mpr ⟨2, n + 2, Nat.prime_two, by omega, rfl⟩,
    Nat.Prime.not_prime_pow (by omega)⟩

theorem tail_card_le_two_iff_consecutive_triple (m : ℕ) :
    (∀ i ≥ m, (primePowGap i).card ≤ 2) ↔
    (∀ k, Nat.nth Nat.Prime m < Nat.nth CompositePrimePow k →
      ∃ q : ℕ, q.Prime ∧ Nat.nth CompositePrimePow k < q ∧
        q < Nat.nth CompositePrimePow (k + 2)) := by
  have hInf := infinite_compositePrimePow
  have mono := Nat.nth_strictMono hInf
  rw [tail_card_le_two_iff_triple]
  constructor
  · intro h k hmk
    exact h _ _ _ hmk (mono (by omega)) (mono (by omega))
      (Nat.nth_mem_of_infinite hInf k) (Nat.nth_mem_of_infinite hInf (k + 1))
      (Nat.nth_mem_of_infinite hInf (k + 2))
  · intro h x y z hmx hxy hyz hx hy hz
    let k := Nat.count CompositePrimePow x
    let l := Nat.count CompositePrimePow y
    let t := Nat.count CompositePrimePow z
    have hx' : Nat.nth CompositePrimePow k = x := Nat.nth_count hx
    have hy' : Nat.nth CompositePrimePow l = y := Nat.nth_count hy
    have hz' : Nat.nth CompositePrimePow t = z := Nat.nth_count hz
    have hkl : k < l := mono.lt_iff_lt.mp (hx'.symm ▸ hy'.symm ▸ hxy)
    have hlt : l < t := mono.lt_iff_lt.mp (hy'.symm ▸ hz'.symm ▸ hyz)
    have hbound : Nat.nth CompositePrimePow (k + 2) ≤ z :=
      hz' ▸ mono.monotone (show k + 2 ≤ t by omega)
    obtain ⟨q, hq, hxq, hqz⟩ := h k (hx'.symm ▸ hmx)
    exact ⟨q, hq, hx' ▸ hxq, hqz.trans_le hbound⟩

end OeisA80101

#print axioms OeisA80101.tail_card_le_two_iff_triple
#print axioms OeisA80101.tail_card_le_two_iff_consecutive_triple
