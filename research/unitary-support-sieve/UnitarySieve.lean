import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Order.Interval.Set.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Uniform sieving and limits of unitary-perfect supports

The finite bounds and limit implications below are formal. The analytic
shell estimate used in the limit theorem is a displayed hypothesis. See Research.md.
-/

open scoped BigOperators

namespace OMASieveBudget

-- The next two lemmas follow the valuation calculation in
-- https://github.com/lefttosolve2/open-math-agents/pull/56633.
private theorem support_valuation {S : Finset ℕ} (hS : ∀ s ∈ S, s.Prime) (l : ℕ) :
    (∏ s ∈ S, s).factorization l = if l ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun s hs => (hS s hs).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun s hs => by rw [(hS s hs).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S l _

private theorem balance_rhs_valuation {a c l : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hS : ∀ s ∈ S, s.Prime) (hl2 : l ≠ 2) :
    ((2 * (2 ^ a * c)) * ∏ s ∈ S, s).factorization l =
      c.factorization l + (if l ∈ S then 1 else 0) := by
  have hprod : (∏ s ∈ S, s) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s hs => (hS s hs).ne_zero
  have htwo : (2 : ℕ) ≠ 0 := by decide
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ htwo
  rw [Nat.factorization_mul (mul_ne_zero htwo (mul_ne_zero hpow hc.ne')) hprod,
    Finsupp.add_apply,
    Nat.factorization_mul htwo (mul_ne_zero hpow hc.ne'), Finsupp.add_apply,
    Nat.factorization_mul hpow hc.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne hl2, Finsupp.single_eq_of_ne hl2, support_valuation hS]
  simp only [zero_add]

/-- The number of terms divisible by an odd prime is bounded by its valuation on the
right-hand side of the balance. -/
theorem card_filter_dvd_add_one_le {a c u l : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hu : 0 < u) (hS : ∀ s ∈ S, s.Prime)
    (hbal : u * (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hl : l.Prime) (hl2 : l ≠ 2) :
    (S.filter fun s => l ∣ 1 + s).card ≤
      c.factorization l + (if l ∈ S then 1 else 0) := by
  have hterm (s : ℕ) : 0 < 1 + s := Nat.zero_lt_succ s |>.trans_eq (Nat.add_comm s 1)
  have hprod : (∏ s ∈ S, (1 + s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ => (hterm s).ne'
  have hval := congrArg (fun n : ℕ => n.factorization l) hbal
  rw [Nat.factorization_mul hu.ne' hprod, Finsupp.add_apply,
    Nat.factorization_prod (fun s _ => (hterm s).ne'), Finsupp.finsetSum_apply,
    balance_rhs_valuation hc hS hl2] at hval
  calc
    (S.filter fun s => l ∣ 1 + s).card =
        ∑ s ∈ S.filter (fun s => l ∣ 1 + s), 1 := by simp
    _ ≤ ∑ s ∈ S.filter (fun s => l ∣ 1 + s), (1 + s).factorization l :=
      Finset.sum_le_sum fun s hs =>
        (hl.dvd_iff_one_le_factorization (hterm s).ne').mp (Finset.mem_filter.mp hs).2
    _ ≤ ∑ s ∈ S, (1 + s).factorization l :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
    _ ≤ c.factorization l + (if l ∈ S then 1 else 0) := by
      rw [← hval]
      exact Nat.le_add_left _ _

/-- The union of the filters for a finite set of odd primes satisfies the sum of their
individual bounds. -/
theorem card_filter_exists_dvd_add_one_le {a c u : ℕ} {S P : Finset ℕ}
    (hc : 0 < c) (hu : 0 < u) (hS : ∀ s ∈ S, s.Prime)
    (hbal : u * (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hP : ∀ l ∈ P, l.Prime ∧ l ≠ 2) :
    (S.filter fun s => ∃ l ∈ P, l ∣ 1 + s).card ≤
      ∑ l ∈ P, (c.factorization l + 1) := by
  have hsub : (S.filter fun s => ∃ l ∈ P, l ∣ 1 + s) ⊆
      P.biUnion (fun l => S.filter fun s => l ∣ 1 + s) := by
    intro s hs
    obtain ⟨hsS, l, hlP, hdvd⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_biUnion.mpr ⟨l, hlP, Finset.mem_filter.mpr ⟨hsS, hdvd⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine Finset.sum_le_sum fun l hlP => (card_filter_dvd_add_one_le hc hu hS hbal
    (hP l hlP).1 (hP l hlP).2).trans ?_
  exact Nat.add_le_add_left (by split <;> decide) _

end OMASieveBudget

namespace UnitarySieve

/-- An interval contains no more support primes than its two-residue sieve survivors
plus the support primes whose successor consumes a sieving prime. -/
theorem interval_cut (S P : Finset ℕ) (L U : ℕ)
    (hs : ∀ n ∈ S, n.Prime) (hsmall : ∀ l ∈ P, l.Prime ∧ l < L) :
    (S.filter (fun n => L ≤ n ∧ n < U)).card ≤
      ((Finset.Ico L U).filter (fun n => ∀ l ∈ P, ¬ l ∣ n ∧ ¬ l ∣ 1+n)).card +
      (S.filter (fun n => ∃ l ∈ P, l ∣ 1+n)).card := by
  classical
  apply le_trans (Finset.card_le_card (t :=
    ((Finset.Ico L U).filter (fun n => ∀ l ∈ P, ¬ l ∣ n ∧ ¬ l ∣ 1+n)) ∪
    (S.filter (fun n => ∃ l ∈ P, l ∣ 1+n))) ?_) (Finset.card_union_le _ _)
  intro n hn
  obtain ⟨hnS, hnL, hnU⟩ := Finset.mem_filter.mp hn
  rw [Finset.mem_union]
  by_cases he : ∃ l ∈ P, l ∣ 1+n
  · exact Or.inr (Finset.mem_filter.mpr ⟨hnS,he⟩)
  · left
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hnL,hnU⟩,?_⟩
    intro l hl
    obtain ⟨hlp,hlt⟩ := hsmall l hl
    exact ⟨fun h => (hlt.trans_le hnL).ne ((Nat.prime_dvd_prime_iff_eq hlp (hs n hnS)).mp h),
      fun h => he ⟨l,hl,h⟩⟩

/-- A finite certificate for any interval. Each allowed residue occurs at most
once in every quotient block that meets the interval. -/
theorem count_wheel (P : Finset ℕ) (L U M : ℕ) (hM : 0 < M)
    (hdiv : ∀ l ∈ P, l ∣ M) :
    ((Finset.Ico L U).filter (fun n => ∀ l ∈ P, ¬ l ∣ n ∧ ¬ l ∣ 1+n)).card ≤
      ((U-1)/M+1-L/M) *
      ((Finset.range M).filter (fun r => ∀ l ∈ P, ¬ l ∣ r ∧ ¬ l ∣ 1+r)).card := by
  classical
  let blocks := Finset.Ico (L/M) ((U-1)/M+1)
  let good := (Finset.range M).filter (fun r => ∀ l ∈ P, ¬ l ∣ r ∧ ¬ l ∣ 1+r)
  have h := Finset.card_le_card_of_injOn (s := (Finset.Ico L U).filter
      (fun n => ∀ l ∈ P, ¬ l ∣ n ∧ ¬ l ∣ 1+n))
      (t := blocks ×ˢ good) (fun n => (n/M,n%M))
  rw [← Nat.card_Ico (L/M) ((U-1)/M+1), ← Finset.card_product]
  apply h
  · intro n hn
    obtain ⟨hLU, hok⟩ := Finset.mem_filter.mp hn
    obtain ⟨hL,hU⟩ := Finset.mem_Ico.mp hLU
    refine Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr
      ⟨Nat.div_le_div_right hL,Nat.lt_succ_of_le (Nat.div_le_div_right (show n ≤ U-1 by omega))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM),?_⟩⟩
    intro l hl
    have hm : n%M ≡ n [MOD l] := Nat.mod_mod_of_dvd n (hdiv l hl)
    exact ⟨fun hd => (hok l hl).1 ((hm.dvd_iff dvd_rfl).mp hd),
      fun hd => (hok l hl).2 ((((Nat.ModEq.refl 1).add hm).dvd_iff dvd_rfl).mp hd)⟩
  · intro n hn m hm hh
    have hq : n/M = m/M := congrArg Prod.fst hh
    have hr : n%M = m%M := congrArg Prod.snd hh
    calc n = n%M + M*(n/M) := (Nat.mod_add_div _ _).symm
         _ = m%M + M*(m/M) := by rw [hq,hr]
         _ = m := Nat.mod_add_div _ _

end UnitarySieve

open scoped BigOperators Function

namespace Wheel

private theorem goodRemainder {p r : ℕ} (hp : 0 < p) :
    (¬ p ∣ r ∧ ¬ p ∣ (1 + r)) ↔ r % p ∈ Set.Ico 1 (p - 1) := by
  have hx : r % p < p := Nat.mod_lt r hp
  have hplus : 1 + r % p ≡ 1 + r [MOD p] :=
    (Nat.ModEq.refl 1).add (Nat.mod_modEq r p)
  have hd : p ∣ (1 + r) ↔ p ∣ (1 + r % p) := by
    simp only [← Nat.modEq_zero_iff_dvd]
    exact ⟨hplus.trans, hplus.symm.trans⟩
  rw [Nat.dvd_iff_mod_eq_zero, hd]
  change (_ ∧ _) ↔ 1 ≤ r % p ∧ r % p < p - 1
  constructor
  · rintro ⟨h₀, h₁⟩
    refine ⟨by omega, ?_⟩
    by_contra! hn
    have heq : 1 + r % p = p := by omega
    apply h₁
    rw [heq]
  · rintro ⟨h₀, h₁⟩
    refine ⟨by omega, ?_⟩
    intro hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < 1 + r % p) hdvd
    omega

/-- In one period for a finite set of primes, exactly the stated product of
residue classes avoids both divisibility conditions at each prime. This also
applies to a set containing the prime 2, when the count is zero. -/
theorem wheel_ncard (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    {r : ℕ | r < ∏ p ∈ P, p ∧ ∀ p ∈ P, ¬ p ∣ r ∧ ¬ p ∣ (1 + r)}.ncard =
      ∏ p ∈ P, (p - 2) := by
  classical
  let R : Set ℕ := {r : ℕ | r < ∏ p ∈ P, p ∧ ∀ p ∈ P, ¬ p ∣ r ∧ ¬ p ∣ (1 + r)}
  let f : R → (∀ p : ↥P, Set.Ico 1 (p.1 - 1)) :=
    fun r p => ⟨r.1 % p.1, (goodRemainder (hP p.1 p.2).pos).mp (r.2.2 p.1 p.2)⟩
  have hcop : Set.Pairwise (↑P : Set ℕ) (Nat.Coprime on id) :=
    fun p hp q hq hpq => (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
  have hne : ∀ p ∈ P, id p ≠ 0 := fun p hp => (hP p hp).ne_zero
  have hbij : Function.Bijective f := by
    constructor
    · intro r s hrs
      have hlist : P.toList.Pairwise (Nat.Coprime on id) :=
        P.nodup_toList.pairwise_of_forall_ne
          (fun p hp q hq hpq => hcop (Finset.mem_toList.mp hp) (Finset.mem_toList.mp hq) hpq)
      have hmod : r.1 ≡ s.1 [MOD (P.toList.map id).prod] := by
        apply (Nat.modEq_list_map_prod_iff hlist).mpr
        intro p hp
        let i : ↥P := ⟨p, Finset.mem_toList.mp hp⟩
        change r.1 % p = s.1 % p
        exact congrArg (fun z : (∀ q : ↥P, Set.Ico 1 (q.1 - 1)) => (z i).1) hrs
      rw [Finset.prod_map_toList] at hmod
      exact Subtype.ext (hmod.eq_of_lt_of_lt r.2.1 s.2.1)
    · intro t
      let a : ℕ → ℕ := fun p => if hp : p ∈ P then (t ⟨p, hp⟩).1 else 0
      let k := Nat.chineseRemainderOfFinset a id P hne hcop
      have hk : (k : ℕ) < ∏ p ∈ P, p :=
        Nat.chineseRemainderOfFinset_lt_prod a id hne hcop
      have hcoord (p : ℕ) (hp : p ∈ P) : (k : ℕ) % p = (t ⟨p, hp⟩).1 := by
        have h := k.2 p hp
        change (k : ℕ) % p = a p % p at h
        have ht : (t ⟨p, hp⟩).1 < p := by
          have ht' := (t ⟨p, hp⟩).2.2
          change (t ⟨p, hp⟩).1 < p - 1 at ht'
          omega
        simpa [a, hp, Nat.mod_eq_of_lt ht] using h
      refine ⟨⟨k, hk, fun p hp => (goodRemainder (hP p hp).pos).mpr ?_⟩, ?_⟩
      · rw [hcoord p hp]
        exact (t ⟨p, hp⟩).2
      · funext p
        exact Subtype.ext (hcoord p.1 p.2)
  change R.ncard = _
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_pi]
  simp only [Nat.card_coe_set_eq, Set.ncard_Ico_nat, Nat.sub_sub, Nat.reduceAdd]
  exact (Finset.prod_subtype P (fun _ => Iff.rfl) (fun p => p - 2)).symm

end Wheel

open scoped BigOperators

namespace OMASieveTransfer

/-- Sift the interval `[L,U)` by the divisors of `n(n+1)`. -/
def adjacent (P : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  (Finset.Ico L U).filter fun n => ∀ p ∈ P, ¬ p ∣ n * (n + 1)

/-- Sift the interval `[L,U)` by the divisors of `m(m+2)`. -/
def twins (P : Finset ℕ) (L U : ℕ) : Finset ℕ :=
  (Finset.Ico L U).filter fun m => ∀ p ∈ P, ¬ p ∣ m * (m + 2)

private theorem prime_dvd_shift_double_iff {p M n : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hpM : p ∣ M) : p ∣ (M + 2 * n) ↔ p ∣ n := by
  have hnot : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  rw [← Nat.dvd_add_iff_right hpM, hp.dvd_mul, or_iff_right hnot]

/-- The map `n ↦ M + 2*n`, for `M` the product of the odd sieve primes,
embeds the adjacent sieve into the twin sieve on the shifted, doubled
interval. Its values are odd, so the twin sieve also admits the prime 2. -/
theorem adjacent_card_le_twins (P : Finset ℕ) (L U : ℕ)
    (hP : ∀ p ∈ P, p.Prime) (h2 : 2 ∉ P) :
    let M := ∏ p ∈ P, p
    (adjacent P L U).card ≤ (twins (insert 2 P) (M + 2 * L) (M + 2 * U)).card := by
  let M := ∏ p ∈ P, p
  change (adjacent P L U).card ≤ (twins (insert 2 P) (M + 2 * L) (M + 2 * U)).card
  have hM : Odd M := by
    dsimp only [M]
    induction P using Finset.induction_on with
    | empty => simp
    | insert p P hp ih =>
      rw [Finset.prod_insert hp]
      exact ((hP p (Finset.mem_insert_self p P)).odd_of_ne_two (by
        rintro rfl
        exact h2 (Finset.mem_insert_self 2 P))).mul
        (ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))
          (fun h => h2 (Finset.mem_insert_of_mem h)))
  refine Finset.card_le_card_of_injOn (fun n : ℕ => M + 2 * n) ?_ ?_
  · intro n hn
    have hn' := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
    obtain ⟨hnL, hnU⟩ := Finset.mem_Ico.mp hn'.1
    apply Finset.mem_coe.mpr
    change M + 2 * n ∈ twins (insert 2 P) (M + 2 * L) (M + 2 * U)
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    intro p hp
    have hadd : M + 2 * n + 2 = M + 2 * (n + 1) := by omega
    rw [hadd]
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rw [Nat.prime_two.dvd_mul]
      obtain ⟨k, hk⟩ := hM
      rw [hk]
      rintro (hdvd | hdvd) <;> omega
    · have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
      have hpM : p ∣ M := Finset.dvd_prod_of_mem id hp
      rw [(hP p hp).dvd_mul, prime_dvd_shift_double_iff (hP p hp) hp2 hpM,
        prime_dvd_shift_double_iff (hP p hp) hp2 hpM, ← (hP p hp).dvd_mul]
      exact hn'.2 p hp
  · intro n _ n' _ heq
    change M + 2 * n = M + 2 * n' at heq
    omega

end OMASieveTransfer

namespace UnitarySieve

/-- Sieve a support interval, paying a valuation budget for the exceptional residues. -/
theorem finite_sieve {a c u : ℕ} {S P : Finset ℕ} (L U : ℕ)
    (hc : 0 < c) (hu : 0 < u) (hs : ∀ n ∈ S, n.Prime)
    (hbal : u * (∏ s ∈ S, (1+s)) = (2*(2^a*c))*∏ s ∈ S, s)
    (hP : ∀ l ∈ P, l.Prime ∧ l ≠ 2 ∧ l < L) :
    (S.filter (fun n => L ≤ n ∧ n < U)).card ≤
      ((U-1)/(∏ l ∈ P, l)+1-L/(∏ l ∈ P, l)) * (∏ l ∈ P, (l-2)) +
      ∑ l ∈ P, (c.factorization l + 1) := by
  classical
  let M := ∏ l ∈ P, l
  let good := (Finset.range M).filter (fun r => ∀ l ∈ P, ¬ l ∣ r ∧ ¬ l ∣ 1+r)
  have hset : (↑good : Set ℕ) = {r : ℕ | r < M ∧ ∀ l ∈ P, ¬ l ∣ r ∧ ¬ l ∣ 1+r} := by
    ext r
    simp [good]
  have hgood : good.card = ∏ l ∈ P, (l-2) := by
    rw [← Set.ncard_coe_finset, hset]
    exact Wheel.wheel_ncard P (fun l hl => (hP l hl).1)
  have hm : 0 < M := Finset.prod_pos fun l hl => (hP l hl).1.pos
  have hw := count_wheel P L U M hm (fun l hl => Finset.dvd_prod_of_mem id hl)
  change _ ≤ _ * good.card at hw
  rw [hgood] at hw
  exact (interval_cut S P L U hs (fun l hl => ⟨(hP l hl).1,(hP l hl).2.2⟩)).trans
    (Nat.add_le_add hw (OMASieveBudget.card_filter_exists_dvd_add_one_le hc hu hs hbal
      (fun l hl => ⟨(hP l hl).1,(hP l hl).2.1⟩)))

/-- All dependence on the exponent disappears from the interval estimate. The
remaining count is the usual twin-pattern sifted set in a translated interval. -/
theorem support_to_twins {a c u : ℕ} {S P : Finset ℕ} (L U : ℕ)
    (hc : 0 < c) (hu : 0 < u) (hs : ∀ n ∈ S, n.Prime)
    (hbal : u * (∏ s ∈ S, (1+s)) = (2*(2^a*c))*∏ s ∈ S, s)
    (hP : ∀ l ∈ P, l.Prime ∧ l ≠ 2 ∧ l < L) :
    let M := ∏ l ∈ P, l
    (S.filter (fun n => L ≤ n ∧ n < U)).card ≤
      (OMASieveTransfer.twins (insert 2 P) (M+2*L) (M+2*U)).card + P.card*c := by
  classical
  have exc := OMASieveBudget.card_filter_exists_dvd_add_one_le hc hu hs hbal
    (fun l hl => ⟨(hP l hl).1,(hP l hl).2.1⟩)
  have hcP : (∑ l ∈ P, (c.factorization l + 1)) ≤ P.card*c := by
    simpa using (Finset.sum_le_sum (s := P) (g := fun _ => c)
      (fun l _ => Nat.factorization_lt l hc.ne'))
  have hsub : ((Finset.Ico L U).filter (fun n => ∀ l ∈ P, ¬ l ∣ n ∧ ¬ l ∣ 1+n)) ⊆
      OMASieveTransfer.adjacent P L U := by
    intro n hn
    obtain ⟨hI,hok⟩ := Finset.mem_filter.mp hn
    refine Finset.mem_filter.mpr ⟨hI,?_⟩
    intro l hl hd
    rcases (hP l hl).1.dvd_mul.mp hd with hd | hd
    · exact (hok l hl).1 hd
    · exact (hok l hl).2 (by simpa [Nat.add_comm] using hd)
  have ht := OMASieveTransfer.adjacent_card_le_twins P L U (fun l hl => (hP l hl).1)
    (fun h => (hP 2 h).2.1 rfl)
  exact (interval_cut S P L U hs (fun l hl => ⟨(hP l hl).1,(hP l hl).2.2⟩)).trans
    (Nat.add_le_add ((Finset.card_le_card hsub).trans ht) (exc.trans hcP))

end UnitarySieve

open scoped BigOperators

/-- A dyadic counting bound of size C 2^j / (j (j+1)) gives a reciprocal
tail bound of size C / k, uniformly over the finite set. -/
theorem reciprocal_tail_le_of_dyadic_card
    (S : Finset ℕ) (k : ℕ) (hk : 1 ≤ k) (C : ℝ)
    (hcard : ∀ j : ℕ, k ≤ j →
      ((S.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))).card : ℝ) ≤
        C * (2 : ℝ) ^ j / ((j : ℝ) * ((j : ℝ) + 1))) :
    (∑ n ∈ S.filter (fun n => 2 ^ k ≤ n), (1 : ℝ) / (n : ℝ)) ≤ C / (k : ℝ) := by
  classical
  let shell (j : ℕ) := S.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))
  let below (m : ℕ) := S.filter (fun n => 2 ^ k ≤ n ∧ n < 2 ^ m)
  let reciprocal (n : ℕ) : ℝ := 1 / (n : ℝ)
  have hC : 0 ≤ C := by
    have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have h := le_trans (Nat.cast_nonneg (α := ℝ) (shell k).card) (hcard k le_rfl)
    have hprod := (le_div_iff₀ (show 0 < (k : ℝ) * ((k : ℝ) + 1) by positivity)).mp h
    exact nonneg_of_mul_nonneg_left (by simpa only [zero_mul] using hprod) (by positivity)
  have hshell (j : ℕ) (hj : k ≤ j) :
      (∑ n ∈ shell j, reciprocal n) ≤ C / (j : ℝ) - C / ((j : ℝ) + 1) := by
    have hjR : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hp : 0 < (2 : ℝ) ^ j := by positivity
    calc
      (∑ n ∈ shell j, reciprocal n) ≤ ∑ _n ∈ shell j, (1 : ℝ) / (2 : ℝ) ^ j := by
        apply Finset.sum_le_sum
        intro n hn
        have h : (2 : ℝ) ^ j ≤ (n : ℝ) := by
          exact_mod_cast (Finset.mem_filter.mp hn).2.1
        exact one_div_le_one_div_of_le hp h
      _ = ((shell j).card : ℝ) * (1 / (2 : ℝ) ^ j) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C * (2 : ℝ) ^ j / ((j : ℝ) * ((j : ℝ) + 1))) * (1 / (2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_right (hcard j hj) (by positivity)
      _ = C / (j : ℝ) - C / ((j : ℝ) + 1) := by
        field_simp [ne_of_gt hp, ne_of_gt hjR, show (j : ℝ) + 1 ≠ 0 by positivity]
        ring
  have hprefix (d : ℕ) :
      (∑ n ∈ below (k + d), reciprocal n) ≤ C / (k : ℝ) - C / ((k + d : ℕ) : ℝ) := by
    induction d with
    | zero =>
        have hempty : below k = ∅ := by
          ext n
          simp only [below, Finset.mem_filter, Finset.notMem_empty, iff_false]
          exact fun h => (not_lt_of_ge h.2.1) h.2.2
        simp [hempty]
    | succ d ih =>
        have hkm : k ≤ k + d := Nat.le_add_right k d
        have hpow : (2 : ℕ) ^ k ≤ 2 ^ (k + d) := pow_right_monotone (by decide : 1 ≤ (2 : ℕ)) hkm
        have hpowsucc : (2 : ℕ) ^ (k + d) ≤ 2 ^ (k + d + 1) :=
          pow_right_monotone (by decide : 1 ≤ (2 : ℕ)) (Nat.le_succ _)
        have hunion : below (k + d + 1) = below (k + d) ∪ shell (k + d) := by
          ext n
          simp only [below, shell, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hn, hlow, hhigh⟩
            rcases lt_or_ge n ((2 : ℕ) ^ (k + d)) with hlt | hge
            · exact Or.inl ⟨hn, hlow, hlt⟩
            · exact Or.inr ⟨hn, hge, hhigh⟩
          · rintro (⟨hn, hlow, hlt⟩ | ⟨hn, hge, hhigh⟩)
            · exact ⟨hn, hlow, hlt.trans_le hpowsucc⟩
            · exact ⟨hn, hpow.trans hge, hhigh⟩
        have hdisjoint : Disjoint (below (k + d)) (shell (k + d)) := by
          apply Finset.disjoint_left.mpr
          intro n h₁ h₂
          exact (not_lt_of_ge (Finset.mem_filter.mp h₂).2.1) (Finset.mem_filter.mp h₁).2.2
        rw [Nat.add_succ, hunion, Finset.sum_union hdisjoint]
        rw [Nat.cast_succ]
        exact (add_le_add ih (hshell (k + d) hkm)).trans (by ring_nf; rfl)
  set m := k + (S.sup id + 1) with hm
  have hcut (n : ℕ) (hn : n ∈ S) : n < 2 ^ m := by
    have hsup : n ≤ S.sup id := Finset.le_sup (f := id) hn
    have hnm : n < m := by omega
    exact hnm.trans (Nat.lt_two_pow_self (n := m))
  have heq : S.filter (fun n => 2 ^ k ≤ n) = below m := by
    ext n
    simp only [below, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, h.2, hcut n h.1⟩, fun h => ⟨h.1, h.2.1⟩⟩
  rw [heq]
  exact (hprefix (S.sup id + 1)).trans (sub_le_self _ (div_nonneg hC (Nat.cast_nonneg _)))

open scoped BigOperators

namespace OMASieveGap

/-- In a solution, the product over any subset is strictly below the target. -/
theorem prefix_product_lt_of_balance {R : ℝ} {a : ℕ} {S T : Finset ℕ} (hTS : T ⊆ S)
    (hbal : (1 + 1 / (2 : ℝ) ^ a) * (∏ s ∈ S, (1 + 1 / (s : ℝ))) = R) :
    (∏ s ∈ T, (1 + 1 / (s : ℝ))) < R := by
  calc
    (∏ s ∈ T, (1 + 1 / (s : ℝ))) ≤ ∏ s ∈ S, (1 + 1 / (s : ℝ)) :=
      Finset.prod_le_prod_of_subset_of_one_le hTS (fun s _ => by positivity)
        (fun s _ _ => le_add_of_nonneg_right (by positivity))
    _ < (1 + 1 / (2 : ℝ) ^ a) * (∏ s ∈ S, (1 + 1 / (s : ℝ))) :=
      lt_mul_of_one_lt_left (Finset.prod_pos fun s _ => by positivity)
        (lt_add_of_pos_right 1 (by positivity))
    _ = R := hbal

/-- A prefix whose product is below the target has a positive logarithmic gap. -/
theorem log_gap_pos_of_prefix_lt {R : ℝ} {T : Finset ℕ}
    (hT : (∏ s ∈ T, (1 + 1 / (s : ℝ))) < R) :
    0 < Real.log (R / ∏ s ∈ T, (1 + 1 / (s : ℝ))) := by
  exact Real.log_pos ((one_lt_div (Finset.prod_pos fun s _ => by positivity)).mpr hT)

/-- If both sources of logarithmic mass above the prefix are small enough, a
solution must contain a new candidate below the cutoff. -/
theorem exists_mem_sdiff_lt_of_log_gap {R : ℝ} {a k : ℕ} {S T : Finset ℕ}
    (hTS : T ⊆ S)
    (hbal : (1 + 1 / (2 : ℝ) ^ a) * (∏ s ∈ S, (1 + 1 / (s : ℝ))) = R)
    (ha : 1 / (2 : ℝ) ^ a < Real.log (R / ∏ s ∈ T, (1 + 1 / (s : ℝ))) / 2)
    (htail : (∑ s ∈ S.filter (fun s => 2 ^ k ≤ s), (1 : ℝ) / (s : ℝ)) <
      Real.log (R / ∏ s ∈ T, (1 + 1 / (s : ℝ))) / 2) :
    ∃ s ∈ S \ T, s < 2 ^ k := by
  by_contra hnone
  have hsub : S \ T ⊆ S.filter (fun s => 2 ^ k ≤ s) := by
    intro s hs
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp hs).1, le_of_not_gt (fun hslt => hnone ⟨s, hs, hslt⟩)⟩
  let f (s : ℕ) : ℝ := 1 + 1 / (s : ℝ)
  let x : ℝ := 1 / (2 : ℝ) ^ a
  have hf (s : ℕ) : 0 < f s := by dsimp [f]; positivity
  have hx : 0 < 1 + x := by dsimp [x]; positivity
  have hsplit : R = (1 + x) * ((∏ s ∈ S \ T, f s) * ∏ s ∈ T, f s) := by
    rw [Finset.prod_sdiff hTS]
    exact hbal.symm
  have hTpos : 0 < ∏ s ∈ T, f s := Finset.prod_pos fun s _ => hf s
  have hRemPos : 0 < ∏ s ∈ S \ T, f s := Finset.prod_pos fun s _ => hf s
  have hprodPos := mul_pos hRemPos hTpos
  have hgap : Real.log (R / ∏ s ∈ T, f s) =
      Real.log (1 + x) + ∑ s ∈ S \ T, Real.log (f s) := by
    rw [hsplit, Real.log_div (mul_pos hx hprodPos).ne' hTpos.ne',
      Real.log_mul hx.ne' hprodPos.ne', Real.log_mul hRemPos.ne' hTpos.ne',
      Real.log_prod (s := S \ T) (fun s _ => (hf s).ne')]
    ring
  have hlogx : Real.log (1 + x) ≤ x := by
    simpa only [add_sub_cancel_left] using Real.log_le_sub_one_of_pos hx
  have hlogsum : (∑ s ∈ S \ T, Real.log (f s)) ≤
      ∑ s ∈ S.filter (fun s => 2 ^ k ≤ s), (1 : ℝ) / (s : ℝ) := by
    calc
      (∑ s ∈ S \ T, Real.log (f s)) ≤ ∑ s ∈ S \ T, (1 : ℝ) / (s : ℝ) := by
        refine Finset.sum_le_sum fun s _ => ?_
        simpa only [f, add_sub_cancel_left] using Real.log_le_sub_one_of_pos (hf s)
      _ ≤ ∑ s ∈ S.filter (fun s => 2 ^ k ≤ s), (1 : ℝ) / (s : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => by positivity)
  change x < Real.log (R / ∏ s ∈ T, f s) / 2 at ha
  change _ < Real.log (R / ∏ s ∈ T, f s) / 2 at htail
  linarith

end OMASieveGap

namespace UnitarySieve

def unitarySum (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)

theorem unitarySum_pos (n : ℕ) : 0 < unitarySum n :=
  Finset.prod_pos fun _ _ => by positivity

/-- Separate the full power of two from the odd component. -/
theorem unitarySum_two_pow_mul {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    unitarySum (2^a*c) = (1+2^a)*unitarySum c := by
  have h2 : ¬ 2 ∣ c := hc.not_two_dvd_nat
  have hnot : 2 ∉ c.primeFactors := fun h => h2 (Nat.dvd_of_mem_primeFactors h)
  have hfac := Nat.factorization_mul (show (2:ℕ)^a ≠ 0 by positivity) hc.pos.ne'
  rw [Nat.prime_two.factorization_pow] at hfac
  unfold unitarySum
  rw [Nat.primeFactors_mul (by positivity) hc.pos.ne', Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert hnot, hfac]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd h2,
    Nat.add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have hne : p ≠ 2 := fun he => hnot (he ▸ hp)
  rw [Finsupp.single_eq_of_ne hne,zero_add]

/-- The ratio controlled by support primes is independent of the binary exponent. -/
theorem normalize {a c : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hS : ∀ p ∈ S, p.Prime)
    (hbal : unitarySum (2^a*c) * (∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p) :
    (1+1/(2:ℝ)^a) * (∏ p ∈ S, (1+1/(p:ℝ))) = (2*c:ℝ)/unitarySum c := by
  rw [unitarySum_two_pow_mul ha hc] at hbal
  have eqR := congrArg (Nat.cast : ℕ → ℝ) hbal
  push_cast at eqR
  have hprod : (∏ p ∈ S, (p:ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => Nat.cast_ne_zero.mpr (hS p hp).ne_zero
  have us : (unitarySum c:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (unitarySum_pos c).ne'
  have factor (p : ℕ) (hp : p ∈ S) : 1+1/(p:ℝ) = (1+p)/p := by
    have h : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p hp).ne_zero
    field_simp
    ring
  rw [Finset.prod_congr rfl factor, Finset.prod_div_distrib]
  field_simp
  linarith only [eqR]

end UnitarySieve

open Filter
open scoped Topology

namespace OMASieveLimit

/-- Some subsequence agrees with its limit on every finite collection of coordinates. -/
theorem exists_subseq_eventually_mem (S : ℕ → Finset ℕ) :
    ∃ (A : Set ℕ) (f : ℕ → ℕ), StrictMono f ∧
      ∀ T : Finset ℕ, ∀ᶠ i in atTop, ∀ n ∈ T, n ∈ S (f i) ↔ n ∈ A := by
  let x (i n : ℕ) : Bool := decide (n ∈ S i)
  obtain ⟨g, f, hf, hg⟩ := CompactSpace.tendsto_subseq x
  refine ⟨{n | g n = true}, f, hf, fun T => (eventually_all_finset T).mpr ?_⟩
  intro n _
  have hn := tendsto_pi_nhds.mp hg n
  rw [nhds_discrete Bool, tendsto_pure] at hn
  filter_upwards [hn] with i hi
  change decide (n ∈ S (f i)) = g n at hi
  rw [← hi, decide_eq_true_eq]

end OMASieveLimit

open Filter
open scoped BigOperators Topology

namespace OMASieveLimit

/-- A locally stabilizing sequence of balanced supports has an infinite limit if
its reciprocal tails are uniformly small and its binary correction vanishes. -/
theorem infinite_of_eventually_mem {S : ℕ → Finset ℕ} {A : Set ℕ} {a : ℕ → ℕ} {R : ℝ}
    (hmem : ∀ T : Finset ℕ, ∀ᶠ i in atTop, ∀ n ∈ T, n ∈ S i ↔ n ∈ A)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i,
      (∑ n ∈ (S i).filter (fun n => K ≤ n), (1 : ℝ) / (n : ℝ)) < ε)
    (ha : Tendsto (fun i => 1 / (2 : ℝ) ^ a i) atTop (𝓝 0))
    (hbal : ∀ i, (1 + 1 / (2 : ℝ) ^ a i) * (∏ s ∈ S i, (1 + 1 / (s : ℝ))) = R) :
    A.Infinite := by
  classical
  intro hfinite
  let T := hfinite.toFinset
  have hT : ∀ᶠ i in atTop, T ⊆ S i := (hmem T).mono fun i hi n hn =>
    (hi n hn).mpr (hfinite.mem_toFinset.mp hn)
  obtain ⟨i, hi⟩ := hT.exists
  have hprod := OMASieveGap.prefix_product_lt_of_balance hi (hbal i)
  let ε : ℝ := Real.log (R / ∏ s ∈ T, (1 + 1 / (s : ℝ))) / 2
  have hε : 0 < ε := half_pos (OMASieveGap.log_gap_pos_of_prefix_lt hprod)
  obtain ⟨K, hK⟩ := htail ε hε
  have htail' (i : ℕ) :
      (∑ n ∈ (S i).filter (fun n => 2 ^ K ≤ n), (1 : ℝ) / (n : ℝ)) < ε := by
    have hsub : (S i).filter (fun n => 2 ^ K ≤ n) ⊆ (S i).filter (fun n => K ≤ n) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnS, hnK⟩
      exact Finset.mem_filter.mpr ⟨hnS, (Nat.lt_two_pow_self (n := K)).le.trans hnK⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)).trans_lt (hK i)
  have ha' : ∀ᶠ i in atTop, 1 / (2 : ℝ) ^ a i < ε := (tendsto_order.mp ha).2 ε hε
  have hcontr : ∀ᶠ i : ℕ in atTop, False := by
    filter_upwards [hT, hmem (Finset.range (2 ^ K)), ha'] with i hi hlocal hsmall
    obtain ⟨n, hn, hnK⟩ :=
      OMASieveGap.exists_mem_sdiff_lt_of_log_gap hi (hbal i) hsmall (htail' i)
    obtain ⟨hnS, hnT⟩ := Finset.mem_sdiff.mp hn
    exact hnT (hfinite.mem_toFinset.mpr ((hlocal n (Finset.mem_range.mpr hnK)).mp hnS))
  exact hcontr.exists.choose_spec

/-- With uniform reciprocal tails, compactness extracts an infinite limit
from any normalized sequence whose binary correction vanishes. -/
theorem exists_infinite_subseq_eventually_mem (S : ℕ → Finset ℕ) (a : ℕ → ℕ) (R : ℝ)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ i,
      (∑ n ∈ (S i).filter (fun n => K ≤ n), (1 : ℝ) / (n : ℝ)) < ε)
    (ha : Tendsto (fun i => 1 / (2 : ℝ) ^ a i) atTop (𝓝 0))
    (hbal : ∀ i, (1 + 1 / (2 : ℝ) ^ a i) * (∏ s ∈ S i, (1 + 1 / (s : ℝ))) = R) :
    ∃ (A : Set ℕ) (f : ℕ → ℕ), A.Infinite ∧ StrictMono f ∧
      ∀ T : Finset ℕ, ∀ᶠ i in atTop, ∀ n ∈ T, n ∈ S (f i) ↔ n ∈ A := by
  obtain ⟨A, f, hf, hmem⟩ := exists_subseq_eventually_mem S
  have htail' (ε : ℝ) (hε : 0 < ε) :
      ∃ K : ℕ, ∀ i, (∑ n ∈ (S (f i)).filter (fun n => K ≤ n), (1 : ℝ) / (n : ℝ)) < ε := by
    obtain ⟨K, hK⟩ := htail ε hε
    exact ⟨K, fun i => hK (f i)⟩
  exact ⟨A, f, infinite_of_eventually_mem hmem htail' (ha.comp hf.tendsto_atTop)
    (fun i => hbal (f i)), hf, hmem⟩

end OMASieveLimit

open Filter
open scoped BigOperators

namespace UnitarySieve

/-- Every finite prefix of a limiting support lies below the target, and some
finite prefix approximates it with arbitrarily small positive logarithmic gap. -/
theorem limiting_product {S : ℕ → Finset ℕ} {a : ℕ → ℕ} {A : Set ℕ} {R : ℝ}
    (hbal : ∀ i, (1+1/(2:ℝ)^(a i)) * (∏ n ∈ S i, (1+1/(n:ℝ))) = R)
    (hstab : ∀ T : Finset ℕ, ∀ᶠ i in atTop, ∀ n ∈ T, n ∈ S i ↔ n ∈ A)
    (hbin : ∀ e : ℝ, 0 < e → ∀ᶠ i in atTop, 1/(2:ℝ)^(a i) < e)
    (htail : ∀ e : ℝ, 0 < e → ∃ k : ℕ, ∀ i,
      (∑ n ∈ (S i).filter (fun n => 2^k ≤ n), (1:ℝ)/n) < e) :
    (∀ T : Finset ℕ, (↑T : Set ℕ) ⊆ A →
      (∏ n ∈ T, (1+1/(n:ℝ))) < R) ∧
    ∀ e : ℝ, 0 < e → ∃ T : Finset ℕ, (↑T : Set ℕ) ⊆ A ∧
      0 < Real.log (R / ∏ n ∈ T, (1+1/(n:ℝ))) ∧
      Real.log (R / ∏ n ∈ T, (1+1/(n:ℝ))) < e := by
  classical
  have strict (T : Finset ℕ) (hT : (↑T : Set ℕ) ⊆ A) :
      (∏ n ∈ T, (1+1/(n:ℝ))) < R := by
    obtain ⟨i,hi⟩ := (hstab T).exists
    exact OMASieveGap.prefix_product_lt_of_balance (fun n hn => (hi n hn).2 (hT hn)) (hbal i)
  refine ⟨strict,?_⟩
  intro e he
  have half := half_pos he
  obtain ⟨k,hk⟩ := htail (e/2) half
  let W := Finset.range (2^k)
  let T := W.filter (fun n => n ∈ A)
  have sub : (↑T : Set ℕ) ⊆ A := fun _ hn => (Finset.mem_filter.mp hn).2
  refine ⟨T, sub, OMASieveGap.log_gap_pos_of_prefix_lt (strict T sub),?_⟩
  by_contra! hgap
  obtain ⟨i,hmem,hi⟩ := ((hstab W).and (hbin _ half)).exists
  have ts : T ⊆ S i := by
    intro n hn
    obtain ⟨hnw,ha⟩ := Finset.mem_filter.mp hn
    exact (hmem n hnw).2 ha
  obtain ⟨n,hn,hsmall⟩ := OMASieveGap.exists_mem_sdiff_lt_of_log_gap ts (hbal i)
    (hi.trans_le (div_le_div_of_nonneg_right hgap (by norm_num)))
    ((hk i).trans_le (div_le_div_of_nonneg_right hgap (by norm_num)))
  have hW : n ∈ W := Finset.mem_range.mpr hsmall
  obtain ⟨hs,hnT⟩ := Finset.mem_sdiff.mp hn
  exact hnT (Finset.mem_filter.mpr ⟨hW,(hmem n hW).1 hs⟩)

end UnitarySieve

open Filter

namespace UnitarySieve

/-- An odd prime outside the fixed core dividing a successor in a limiting
support must itself be a vertex of that support. -/
theorem limit_closed {a u : ℕ → ℕ} {S : ℕ → Finset ℕ} {A : Set ℕ} {c : ℕ}
    (hs : ∀ i n, n ∈ S i → n.Prime)
    (hbal : ∀ i, u i * (∏ s ∈ S i, (1+s)) = (2*(2^(a i)*c))*∏ s ∈ S i, s)
    (hstab : ∀ T : Finset ℕ, ∀ᶠ i in atTop, ∀ n ∈ T, n ∈ S i ↔ n ∈ A)
    {n l : ℕ} (hn : n ∈ A) (hl : l.Prime) (hl2 : l ≠ 2)
    (hlc : ¬ l ∣ c) (hd : l ∣ 1+n) : l ∈ A := by
  classical
  obtain ⟨i,hi⟩ := (hstab {n,l}).exists
  have hnS := (hi n (by simp)).2 hn
  have hprod := hd.trans (Finset.dvd_prod_of_mem (fun s => 1+s) hnS)
  have hright := (hbal i) ▸ (dvd_mul_of_dvd_right hprod (u i))
  have h2 : ¬ l ∣ 2 := fun h => hl2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h)
  have hcore : ¬ l ∣ 2*(2^(a i)*c) := by
    intro h
    rcases hl.dvd_mul.mp h with h | h
    · exact h2 h
    rcases hl.dvd_mul.mp h with h | h
    · exact h2 (hl.dvd_of_dvd_pow h)
    · exact hlc h
  obtain ⟨s,hsS,hls⟩ := (hl.prime.dvd_finsetProd_iff _).mp ((hl.dvd_mul.mp hright).resolve_left hcore)
  have he := (Nat.prime_dvd_prime_iff_eq hl (hs i s hsS)).mp hls
  exact (hi l (by simp)).1 (he ▸ hsS)

end UnitarySieve

open Filter
open scoped Topology BigOperators

namespace UnitarySieve

/-- Arithmetic and product constraints on the limiting set. -/
structure LimitProfile (c : ℕ) (A : Set ℕ) : Prop where
  infinite : A.Infinite
  prime : ∀ n ∈ A, n.Prime
  closed : ∀ n ∈ A, ∀ l : ℕ, l.Prime → l ≠ 2 → ¬ l ∣ c → l ∣ 1+n → l ∈ A
  below : ∀ T : Finset ℕ, (↑T : Set ℕ) ⊆ A →
    (∏ n ∈ T, (1+1/(n:ℝ))) < (2*c:ℝ)/unitarySum c
  approximate : ∀ e : ℝ, 0 < e → ∃ T : Finset ℕ, (↑T : Set ℕ) ⊆ A ∧
    0 < Real.log (((2*c:ℝ)/unitarySum c) / ∏ n ∈ T, (1+1/(n:ℝ))) ∧
    Real.log (((2*c:ℝ)/unitarySum c) / ∏ n ∈ T, (1+1/(n:ℝ))) < e

/-- The analytic input is the displayed uniform shell count. All subsequent
steps, from the original integer balance to an infinite limit, are formal. -/
theorem profile_of_dyadic_bound {c : ℕ} (hc : Odd c) (S : ℕ → Finset ℕ) (a : ℕ → ℕ)
    (ha : ∀ i, 0 < a i) (hs : ∀ i p, p ∈ S i → p.Prime)
    (hbal : ∀ i, unitarySum (2^(a i)*c) * (∏ p ∈ S i, (1+p)) =
      (2*(2^(a i)*c))*∏ p ∈ S i, p)
    (hbin : Tendsto (fun i => 1/(2:ℝ)^(a i)) atTop (𝓝 0))
    (C : ℝ) (hcount : ∀ i (j : ℕ), 1 ≤ j →
      (((S i).filter (fun n => 2^j ≤ n ∧ n < 2^(j+1))).card : ℝ) ≤
      C*(2:ℝ)^j/((j:ℝ)*((j:ℝ)+1))) :
    ∃ (A : Set ℕ) (f : ℕ → ℕ), StrictMono f ∧ LimitProfile c A ∧
      ∀ T : Finset ℕ, ∀ᶠ i in atTop, ∀ n ∈ T, n ∈ S (f i) ↔ n ∈ A := by
  classical
  have hR (i : ℕ) := normalize (ha i) hc (hs i) (hbal i)
  have small (e : ℝ) (he : 0 < e) : ∃ k : ℕ, ∀ i,
      (∑ n ∈ (S i).filter (fun n => 2^k ≤ n), (1:ℝ)/n) < e := by
    obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (C/e))
    have hk0 : 0 < (k:ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hk)
    have hkn : 1 ≤ k := by exact_mod_cast (show 0 < (k:ℝ) from hk0)
    have hke := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hk)
    refine ⟨k, fun i => (reciprocal_tail_le_of_dyadic_card (S i) k hkn C
      (fun j hj => hcount i j (hkn.trans hj))).trans_lt ?_⟩
    exact (div_lt_iff₀ hk0).mpr (by simpa [mul_comm] using hke)
  obtain ⟨A,f,hInf,hf,hmem⟩ := OMASieveLimit.exists_infinite_subseq_eventually_mem S a _
    (fun e he => by obtain ⟨k,hk⟩ := small e he; exact ⟨2^k,hk⟩) hbin hR
  have prod := limiting_product (fun i => hR (f i)) hmem
    (fun e he => (tendsto_order.mp (hbin.comp hf.tendsto_atTop)).2 e he)
    (fun e he => by obtain ⟨k,hk⟩ := small e he; exact ⟨k,fun i => hk (f i)⟩)
  refine ⟨A,f,hf,⟨hInf,?_,?_,prod.1,prod.2⟩,hmem⟩
  · intro n hn
    obtain ⟨i,hi⟩ := (hmem {n}).exists
    exact hs _ n ((hi n (by simp)).2 hn)
  · intro n hn l hl hl2 hlc hd
    exact limit_closed (fun i => hs (f i)) (fun i => hbal (f i)) hmem hn hl hl2 hlc hd

end UnitarySieve

open Filter
open scoped Topology

namespace UnitarySieve

/-- An escaping seed from the fork in H1 makes the binary correction vanish. -/
theorem binary_vanishes_of_seed (a z : ℕ → ℕ)
    (hlarge : ∀ i, i ≤ z i) (hseed : ∀ i, z i ∣ 2^(a i)+1) :
    Tendsto (fun i => 1/(2:ℝ)^(a i)) atTop (𝓝 0) := by
  have ha : Tendsto a atTop atTop := tendsto_atTop.mpr fun b => by
    filter_upwards [eventually_ge_atTop (2^b+2)] with i hi
    have hz := Nat.le_of_dvd (Nat.succ_pos ((2:ℕ)^(a i))) (hseed i)
    by_contra! hab
    have hpow : (2:ℕ)^(a i) ≤ 2^b := pow_right_monotone (by decide : 1 ≤ (2:ℕ)) hab.le
    have := hlarge i
    omega
  have hp := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).comp ha
  simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hp)

end UnitarySieve

namespace UnitarySieve

-- Literal H1 from the reduction by @tsik2011-dev.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/56633 (via LTS Wiki)
def ForkBound : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2 ^ a + 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p < r → p * r ∣ 1 + q →
      let d := orderOf (2 : ZMod q) / 2
      ∀ ell z : ℕ, ell.Prime → max c 2 < ell → ell ∣ a / d →
        z ∈ S → z ≠ q → z ∣ 2 ^ a + 1 → ¬ z ∣ 1 + q → orderOf (-(2 ^ d : ZMod z)) = ell →
      ∀ g ∈ S, g.Prime → c < g → g ∣ 1 + p → ¬ g ∣ 2 ^ a + 1 →
      g ≠ q → g ≠ p → g ≠ r → g ≠ z → (∀ s ∈ S.erase p, ¬ g ∣ 1 + s) →
      min (min p z) g ≤ B

/-- Under the dyadic counting estimate, failure of the literal desk leaf forces
an infinite, successor-closed set of primes with the prescribed limiting product. -/
theorem obstruction_of_not_forkBound
    (hcount : ∀ c : ℕ, Odd c → ∃ C : ℝ, ∀ a : ℕ, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime) →
      unitarySum (2^a*c) * (∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p →
      ∀ j : ℕ, 1 ≤ j →
        ((S.filter (fun n => 2^j ≤ n ∧ n < 2^(j+1))).card : ℝ) ≤
        C*(2:ℝ)^j/((j:ℝ)*((j:ℝ)+1)))
    (hfail : ¬ ForkBound) :
    ∃ c : ℕ, Odd c ∧ (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) ∧
      ∃ A : Set ℕ, LimitProfile c A := by
  classical
  by_contra hnone
  apply hfail
  intro c hc hpower
  by_contra hnoB
  have large (i : ℕ) : ∃ a : ℕ, ∃ S : Finset ℕ, ∃ z : ℕ,
      0 < a ∧ (∀ p ∈ S, p.Prime) ∧
      unitarySum (2^a*c) * (∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p ∧
      i ≤ z ∧ z ∣ 2^a+1 := by
    by_contra he
    apply hnoB
    refine ⟨i,?_⟩
    intro a S
    dsimp only
    intro ha _hcard _hvalid hs eqn q _hq _hqseed p r _hp _hr _hpS _hrS _hpr _hfork
      ell z _hell _hcl _hlift _hzS _hzq hz _hzfork _hord
      g _hgS _hg _hcg _hgp _hgn _hgq _hgnp _hgr _hgz _huniq
    by_contra! hmin
    have hil : i < min p z := lt_of_lt_of_le hmin (min_le_left _ _)
    exact he ⟨a,S,z,by omega,fun t ht => (hs t ht).1,eqn,(hil.trans_le (min_le_right _ _)).le,hz⟩
  choose a S z ha hs eqn hl hz using large
  obtain ⟨C,hC⟩ := hcount c hc
  obtain ⟨A,_,_,hp,_⟩ := profile_of_dyadic_bound hc S a ha hs eqn
    (binary_vanishes_of_seed a z hl hz) C (fun i => hC (a i) (S i) (hs i) (eqn i))
  exact hnone ⟨c,hc,hpower,A,hp⟩

end UnitarySieve

#print axioms OMASieveBudget.card_filter_dvd_add_one_le
#print axioms Wheel.wheel_ncard
#print axioms UnitarySieve.finite_sieve
#print axioms UnitarySieve.support_to_twins
#print axioms reciprocal_tail_le_of_dyadic_card
#print axioms OMASieveGap.exists_mem_sdiff_lt_of_log_gap
#print axioms UnitarySieve.normalize
#print axioms OMASieveLimit.exists_infinite_subseq_eventually_mem
#print axioms UnitarySieve.limiting_product
#print axioms UnitarySieve.limit_closed
#print axioms UnitarySieve.profile_of_dyadic_bound
#print axioms UnitarySieve.binary_vanishes_of_seed
#print axioms UnitarySieve.obstruction_of_not_forkBound
