import FormalConjecturesUtil
import Mathlib

/-!
# Two certificates for the large-sumset extraction step of Erdős problem 142

* `E142Lower.budget_one_counterexample` checks every premise on 18 points of [1,31]
  and rules out budget 1 for any subset, palette, coloring and exception family.
* `E142.translated_chart` gives budget 2 on every nonempty subset of the translated
  base-19 digit cube with alphabet {0,1,2,4,5,7,8,9}. Pair the high digits and set
  h=1 for an even number of digits or h=19 for an odd number. The natural interval
  has N=(h*361^k+1)/2.

The digit-pair method builds on @ReSparkOS's budget-3 note on the problem desk.
Here 80 masks cover each allowed pair at least 34 times. An unpaired low digit may
retain progressions, each charged to a distinct point in its fiber.
-/

namespace E142Lower

def ambient : Finset ℕ := {1, 2, 3, 5, 6, 8, 9, 15, 16, 17, 19, 20, 24, 26, 27, 29, 30, 31}

def progressions (B : Finset ℕ) : Finset (ℕ × ℕ) :=
  (B ×ˢ Finset.Icc 1 31).filter (fun p => p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B)

theorem ambient_card : ambient.card = 18 := by decide

-- These progressions leave at most seven incidences at each point.
def sample : Finset (ℕ × ℕ) :=
  {(1, 1), (1, 2), (1, 4), (1, 7), (1, 8), (1, 14), (2, 3), (2, 14),
    (3, 3), (3, 6), (3, 12), (3, 13), (3, 14), (5, 11), (5, 12), (6, 9),
    (6, 10), (8, 8), (8, 9), (8, 11), (9, 10), (9, 11), (15, 1),
    (15, 2), (16, 4), (17, 7), (19, 5), (24, 3), (27, 2), (29, 1)}

def incident (x : ℕ) (p : ℕ × ℕ) : Prop :=
  x = p.1 ∨ x = p.1 + p.2 ∨ x = p.1 + 2 * p.2

instance (x : ℕ) (p : ℕ × ℕ) : Decidable (incident x p) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def lost (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  sample.filter (fun p => p.1 ∈ S ∨ p.1 + p.2 ∈ S ∨ p.1 + 2 * p.2 ∈ S)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sample_subset : sample ⊆ progressions ambient := by decide

theorem sample_card : sample.card = 30 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem finite_degree : ∀ x : Fin 32, (sample.filter (incident x.val)).card ≤ 7 := by decide

theorem ambient_lt {x : ℕ} (hx : x ∈ ambient) : x < 32 := by
  simp [ambient] at hx
  omega

theorem lost_card (S : Finset ℕ) (hS : S ⊆ ambient) : (lost S).card ≤ 7 * S.card := by
  induction S using Finset.induction_on with
  | empty => simp [lost]
  | @insert x S hx ih =>
    have hxl : x < 32 := ambient_lt (hS (Finset.mem_insert_self _ _))
    have hSub : S ⊆ ambient := fun _ h => hS (Finset.mem_insert_of_mem h)
    have hcover : lost (insert x S) ⊆ sample.filter (incident x) ∪ lost S := by
      intro p hp
      simp [lost, incident] at hp ⊢
      tauto
    have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have hdeg := finite_degree ⟨x, hxl⟩
    change (sample.filter (incident x)).card ≤ 7 at hdeg
    have hi := ih hSub
    rw [Finset.card_insert_of_notMem hx]
    omega

theorem covered (B : Finset ℕ) : sample ⊆ progressions B ∪ lost (ambient \ B) := by
  intro p hp
  have hpA := sample_subset hp
  simp only [progressions, Finset.mem_filter, Finset.mem_product] at hpA
  simp only [Finset.mem_union, progressions, Finset.mem_filter, Finset.mem_product,
    lost, Finset.mem_sdiff]
  by_cases h₁ : p.1 ∈ B <;> by_cases h₂ : p.1 + p.2 ∈ B <;>
    by_cases h₃ : p.1 + 2 * p.2 ∈ B <;> tauto

theorem retained_bound (B : Finset ℕ) (hB : B ⊆ ambient) :
    30 ≤ (progressions B).card + 7 * (18 - B.card) := by
  have h := (Finset.card_le_card (covered B)).trans (Finset.card_union_le _ _)
  rw [sample_card] at h
  have hl := lost_card (ambient \ B) (Finset.sdiff_subset)
  rw [Finset.card_sdiff_of_subset hB, ambient_card] at hl
  omega

theorem numerical_bound (n t : ℕ) (hn : 0 < n) (hn' : n ≤ 18)
    (ht : 30 ≤ t + 7 * (18 - n)) :
    31 * n ^ 3 < 18 ^ 3 * (n + t) := by
  interval_cases n <;> norm_num at * <;> omega

theorem strict_card_bound (B : Finset ℕ) (hB : B ⊆ ambient) (hne : B.Nonempty) :
    31 * B.card ^ 3 < 18 ^ 3 * (B.card + (progressions B).card) := by
  apply numerical_bound _ _ (Finset.card_pos.mpr hne)
  · simpa only [ambient_card] using Finset.card_le_card hB
  · exact retained_bound B hB

end E142Lower

/- A finite obstruction to using budget one in the large-sumset extraction. -/

namespace E142Lower

theorem ambient_subset : ambient ⊆ Finset.Icc 1 31 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem no_four_finite : ∀ a d : Fin 32, 0 < d.val →
    a.val ∈ ambient → a.val + d.val ∈ ambient → a.val + 2 * d.val ∈ ambient →
    a.val + 3 * d.val ∉ ambient := by decide

theorem ambient_free : (ambient : Set ℕ).IsAPOfLengthFree 4 := by
  intro S hS hAP
  obtain ⟨a, d, hcard, hset⟩ := hAP
  have mem (k : ℕ) (hk : (k : ℕ∞) < 4) : a + k * d ∈ S := by
    rw [hset]
    exact ⟨k, hk, by simp⟩
  have h₀ := mem 0 (by decide)
  simp at h₀
  have hd : 0 < d := by
    by_contra! h
    have hd0 : d = 0 := by omega
    have hsingleton : S = ({a} : Set ℕ) := by
      apply Set.Subset.antisymm
      · intro x hx
        rw [hset] at hx
        obtain ⟨k, _, rfl⟩ := hx
        simp [hd0]
      · simpa using h₀
    rw [hsingleton] at hcard
    norm_num at hcard
  have h₁ := hS (mem 1 (by decide))
  have h₂ := hS (mem 2 (by decide))
  have h₃ := hS (mem 3 (by decide))
  have ha : a < 32 := ambient_lt (hS h₀)
  have hs : d < 32 := by
    have h := ambient_lt h₃
    omega
  have hfin := no_four_finite ⟨a, ha⟩ ⟨d, hs⟩ hd (hS h₀)
  exact False.elim (hfin (by simpa using h₁) h₂ h₃)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem flat_finite : ∀ t M : Fin 31, 0 < M.val →
    31 * (ambient ∩ Finset.Icc (t.val+1) (t.val+M.val)).card^3 < M.val * ambient.card^3 := by
  decide

theorem ambient_flat (t M : ℕ) (hM : 0 < M) (hupper : M < 31) :
    31 * (ambient ∩ Finset.Icc (t+1) (t+M)).card^3 < M * ambient.card^3 := by
  by_cases ht : t < 31
  · exact flat_finite ⟨t, ht⟩ ⟨M, hupper⟩ hM
  · have he : ambient ∩ Finset.Icc (t+1) (t+M) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxA, hxI⟩ := Finset.mem_inter.mp hx
      have hu := ambient_lt hxA
      have hl := (Finset.mem_Icc.mp hxI).1
      omega
    rw [he, ambient_card]
    simp only [Finset.card_empty, zero_pow (by decide : 3 ≠ 0), mul_zero]
    positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem ambient_rich : 31 < (progressions ambient).card := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem ambient_large_sumset :
    31 * ambient.card < ((ambient ×ˢ ambient).image (fun p => p.1 + p.2)).card^2 := by
  decide

def extraction (K : ℕ) : Prop :=
  ∃ B ⊆ ambient, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ×ℕ)),
    (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
      c a = c (a+t) → c (a+t) = c (a+2*t) → (a,t)∈E) ∧
    ambient.card^3*q^2*(B.card+E.card) ≤ K*31*B.card^3

theorem extraction_cost {K : ℕ} (h : extraction K) : 2 ≤ K := by
  obtain ⟨B, hB, hne, q, c, E, hc, hcost⟩ := h
  have hbpos : 0 < B.card := Finset.card_pos.mpr hne
  rw [ambient_card] at hcost
  have hK : K ≤ 1 → False := by
    intro hK
    have hK31 : K * 31 ≤ 31 := by omega
    have hb : 18^3*q^2*(B.card+E.card) ≤ 31*B.card^3 :=
      hcost.trans (Nat.mul_le_mul_right (B.card^3) hK31)
    have hq : 0 < q := (Nat.zero_le _).trans_lt (c 0).isLt
    by_cases ho : q = 1
    · subst q
      have hsub : progressions B ⊆ E := by
        rintro ⟨a, t⟩ hp
        obtain ⟨hpair, ham, haz⟩ := Finset.mem_filter.mp hp
        obtain ⟨ha, ht⟩ := Finset.mem_product.mp hpair
        exact hc a t (Finset.mem_Icc.mp ht).1 ha ham haz
          (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      have hcard := Finset.card_le_card hsub
      have hn := strict_card_bound B hB hne
      norm_num at hb hn
      omega
    · have hcard : B.card ≤ 18 := by
        simpa only [ambient_card] using Finset.card_le_card hB
      have hq2 : 4 ≤ q^2 := by
        have hq' : 2 ≤ q := by omega
        exact Nat.pow_le_pow_left hq' 2
      have hbsq : B.card ^ 2 ≤ 18 ^ 2 := Nat.pow_le_pow_left hcard 2
      have hcoeff : 31 * B.card ^ 2 < 18 ^ 3 * q ^ 2 := by
        norm_num at hbsq ⊢
        omega
      have hstrict : 31 * B.card ^ 3 < 18 ^ 3 * q ^ 2 * (B.card + E.card) := calc
        31 * B.card ^ 3 = (31 * B.card ^ 2) * B.card := by ring
        _ < (18 ^ 3 * q ^ 2) * B.card := Nat.mul_lt_mul_of_pos_right hcoeff hbpos
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      exact (not_lt_of_ge hb) hstrict
  by_contra! hn
  exact hK (by omega)

/-- The same instance satisfies every large-sumset hypothesis and excludes budget one. -/
theorem budget_one_counterexample :
    ∃ (N : ℕ) (A : Finset ℕ), 0 < N ∧ A ⊆ Finset.Icc 1 N ∧
      (A : Set ℕ).IsAPOfLengthFree 4 ∧
      (∀ t M : ℕ, 0 < M → M < N →
        N*(A ∩ Finset.Icc (t+1) (t+M)).card^3 < M*A.card^3) ∧
      N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card ∧
      N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 ∧
      ¬ ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ×ℕ)),
        (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
          c a = c (a+t) → c (a+t) = c (a+2*t) → (a,t)∈E) ∧
        A.card^3*q^2*(B.card+E.card) ≤ 1*N*B.card^3 := by
  exact ⟨31, ambient, by decide, ambient_subset, ambient_free, ambient_flat,
    ambient_rich, ambient_large_sumset, fun h => by have := extraction_cost h; omega⟩

end E142Lower

namespace E142
open Finset
def alphabet : Finset ℕ := {0,1,2,4,5,7,8,9}
def pairs : Finset ℕ := (alphabet ×ˢ alphabet).image (fun p => 19*p.1+p.2)
def words : Array ℕ := #[0x140001860002c0000000528029000000000cc018280224,
0x109801020066000000001280094000000068c00c200026,
0x2801860034000000014a000250000000cc0014180091,
0x13001840034600000004a000250000000cc0008100213,
0x1120030500066000000148000a5000000005800c300280,
0x1908010200066000000148000a40000000c58004300190,
0x48802830066000000001280294000000068000c300005,
0xc8000860062c0000000520029000000000cc008100321,
0x53000b100022000000182801a2000000068000d180013,
0x10000360062c00000018b0018100000008800109801a3,
0xca0023400440000000141801160000000058018b00320,
0xd180213004400000000c0803160000000c58001b00020,
0x9801a3003400000000d10030500000000440058800a6,
0x8001b0003460000000d1802060000000044019080316,
0x190003160002c00000008b002830000000880011a00194,
0x18b0032100022000000103001a3000000068c00d800010,
0xd180214004480000000c1801320000000c58000800224,
0xd180214004480000000c1801320000000c58000800224,
0xd180214004480000000c1801320000000c58000800224,
0xc28023400440000000148801160000000614011a00220,
0xc28023400440000000148801160000000614011a00220,
0xc28023400440000000148801160000000614011a00220,
0x18b000a10012200000018300132000000068c001000091,
0x18b000a10012200000018300132000000068c001000091,
0x18b000a10012200000018300132000000068c001000091,
0x110002340030a00000008b002910000000880011a00185,
0x110002340030a00000008b002910000000880011a00185,
0x110002340030a00000008b002910000000880011a00185,
0x112000100062c000000099001830000000890010a001a3,
0x112000100062c000000099001830000000890010a001a3,
0x112000100062c000000099001830000000890010a001a3,
0x143000b100022000000112801a20000000a18005880011,
0x143000b100022000000112801a20000000a18005880011,
0x143000b100022000000112801a20000000a18005880011,
0x488002000346000000099003060000000244005080316,
0x488002000346000000099003060000000244005080316,
0x488002000346000000099003060000000244005080316,
0x8800b10050c0000000d1002250000000044005880286,
0x8800b10050c0000000d1002250000000044005880286,
0x8800b10050c0000000d1002250000000044005880286,
0x880186003440000000d08020500000000cc018b00220,
0x9801a20034000000005280206000000044800c300234,
0x110001860022c00000010b002810000000cc000d180011,
0x11a0018600224000000103000a5000000068000d100013,
0x1100031600066000000102801a1000000068800c300011,
0x190001160002c00000014a00181000000048800c3000b1,
0x8801a30066000000014080216000000045800c300220,
0x5880186002440000000c0802940000000058008b00320,
0x142800000046200000005a001320000000a14010080036,
0x1430001000448000000058800b10000000894000880286,
0x142800000046200000005a001320000000a140100801b0,
0x143000110044a000000058800b10000000890000800286,
0x1b002010050a000000099000b400000008c4000000285,
0xc2800200012200000011a002340000000a44011000185,
0xd8002010050a000000099000b400000008c4000000285,
0xc2802200052200000011a002340000000244001000185,
0x1980028300306000000001802240000000a4000d180105,
0x1980028300306000000001802240000000a4000d180105,
0x1980028300306000000001802240000000a4000d180105,
0x18a002830030c00000010900204000000004400d1001a3,
0x18a002830030c00000010900204000000004400d1001a3,
0x18a002830030c00000010900204000000004400d1001a3,
0x19803050060c000000180000910000000094018b00282,
0x19803050060c000000180000910000000094018b00282,
0x19803050060c000000180000910000000094018b00282,
0xd1801a200022000000102002120000000618014180314,
0xd1801a200022000000102002120000000618014180314,
0xd1801a200022000000102002120000000618014180314,
0x82801a30052000000011200003000000060c014180330,
0x82801a30052000000011200003000000060c014180330,
0x82801a30052000000011200003000000060c014180330,
0x51803050030c000000090800810000000880008b00316,
0x51803050030c000000090800810000000880008b00316,
0x51803050030c000000090800810000000880008b00316,
0x141003160004a000000048803000000000c18018280033,
0x141003160004a000000048803000000000c18018280033,
0x141003160004a000000048803000000000c18018280033,
0x18b00116004400000000408012100000006180182800a3,
0x18b00116004400000000408012100000006180182800a3,
0x18b00116004400000000408012100000006180182800a3]
def kept (w : Fin 80) (x : ℕ) : Bool := (words[w.val]!).testBit x

theorem pairs_size : pairs.card = 64 := by decide
theorem pair_small : ∀ x ∈ pairs, x ≤ 180 := by decide
theorem letter_small : ∀ x ∈ alphabet, x ≤ 9 := by decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem mask_cover : ∀ x ∈ pairs, 34 ≤ ((univ : Finset (Fin 80)).filter (fun w => kept w x)).card := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem shifted_mask_empty : ∀ w : Fin 80, ∀ d ∈ Finset.Icc 1 180,
    let m := words[w.val]!
    m &&& (m >>> d) &&& (m >>> (2*d)) = 0 := by decide +kernel

private theorem no_increasing (w : Fin 80) (x : ℕ) (_hx : x ∈ pairs) (y : ℕ) (hy : y ∈ pairs)
    (h : x < y) (h0 : kept w x) (h1 : kept w y) : kept w (2*y-x) = false := by
  let d := y-x
  have hd : d ∈ Finset.Icc 1 180 := Finset.mem_Icc.mpr ⟨by dsimp [d]; omega,
    by have := pair_small y hy; dsimp [d]; omega⟩
  have ht := congrArg (fun m : ℕ => m.testBit x) (shifted_mask_empty w d hd)
  simp only [Nat.testBit_and,Nat.testBit_shiftRight] at ht
  have e1 : d+x=y := by dsimp [d]; omega
  have e2 : 2*d+x=2*y-x := by dsimp [d]; omega
  change (words[w.val]!).testBit x = true at h0
  change (words[w.val]!).testBit y = true at h1
  change (words[w.val]!).testBit (2*y-x) = false
  simpa [e1,e2,h0,h1] using ht

theorem mask_free (w : Fin 80) {x y z : ℕ} (hx : x ∈ pairs) (hy : y ∈ pairs) (hz : z ∈ pairs)
    (h0 : kept w x) (h1 : kept w y) (h2 : kept w z) (h : x+z=2*y) : x=z := by
  rcases lt_trichotomy x z with hl | he | hg
  · have H := no_increasing w x hx y hy (by omega) h0 h1
    rw [show 2*y-x=z by omega] at H
    simp_all
  · exact he
  · have H := no_increasing w z hz y hy (by omega) h2 h1
    rw [show 2*y-z=x by omega] at H
    simp_all
end E142

open Finset

namespace E142

/-- Choose one member of an indexed cover on each coordinate. The coverage lower
bound is preserved for every subset, even when its coordinates are dependent. -/
theorem tensor_cover {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (W : Finset ι) (hw : W.Nonempty) (C : ℕ → ι → Finset α) (A : Finset α) (u : ℕ)
    (hcov : ∀ i, ∀ a ∈ A, u ≤ (W.filter (fun w => a ∈ C i w)).card) (k : ℕ) :
    ∃ f : ℕ → ι, ∃ B ⊆ A, (∀ i < k, B ⊆ C i (f i)) ∧
      u^k*A.card ≤ W.card^k*B.card := by
  classical
  induction k with
  | zero =>
    exact ⟨fun _ => hw.choose, A, Subset.rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨g,B,hBA,hg,hsize⟩ := ih
    have hsum : B.card*u ≤ ∑ w ∈ W, (B.filter fun a => a ∈ C k w).card := by
      calc
        _ = ∑ _a ∈ B, u := by simp
        _ ≤ ∑ a ∈ B, (W.filter fun w => a ∈ C k w).card :=
          sum_le_sum fun a ha => hcov k a (hBA ha)
        _ = _ := by
          simp only [card_filter]
          rw [sum_comm]
    obtain ⟨w,hw',hm⟩ := W.exists_max_image (fun w => (B.filter fun a => a ∈ C k w).card) hw
    let D := B.filter (fun a => a ∈ C k w)
    have hD : B.card*u ≤ W.card*D.card := hsum.trans (calc
      _ ≤ ∑ _w' ∈ W, D.card := sum_le_sum fun j hj => hm j hj
      _ = _ := by simp)
    refine ⟨Function.update g k w,D,(filter_subset ..).trans hBA,?_,?_⟩
    · intro i hi a ha
      by_cases he : i=k
      · subst i
        simpa [D] using (mem_filter.mp ha).2
      · simpa [Function.update_of_ne he] using hg i (by omega) (mem_filter.mp ha).1
    · calc
        _ = (u^k*A.card)*u := by ring
        _ ≤ (W.card^k*B.card)*u := Nat.mul_le_mul_right _ hsize
        _ = W.card^k*(B.card*u) := by ring
        _ ≤ W.card^k*(W.card*D.card) := Nat.mul_le_mul_left _ hD
        _ = _ := by ring

end E142

namespace E142Digits

def block (x i : ℕ) : ℕ := x / 361 ^ i % 361

@[simp] theorem block_zero (x : ℕ) : block x 0 = x % 361 := by simp [block]

theorem block_succ (x i : ℕ) : block x (i+1) = block (x / 361) i := by
  simp [block, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm]

theorem split19 {x y z : ℕ} (h : x+z = 2*y)
    (hx : x%19 ≤ 9) (hy : y%19 ≤ 9) (hz : z%19 ≤ 9) :
    x%19 + z%19 = 2*(y%19) ∧ x/19 + z/19 = 2*(y/19) := by omega

theorem split361 {x y z : ℕ} (h : x+z = 2*y)
    (hx : x%361 ≤ 180) (hy : y%361 ≤ 180) (hz : z%361 ≤ 180) :
    x%361 + z%361 = 2*(y%361) ∧ x/361 + z/361 = 2*(y/361) := by omega

theorem blocks_ap {x y z k : ℕ} (h : x+z = 2*y)
    (hb : ∀ i < k, block x i ≤ 180 ∧ block y i ≤ 180 ∧ block z i ≤ 180) :
    ∀ i < k, block x i + block z i = 2 * block y i := by
  induction k generalizing x y z with
  | zero => simp
  | succ k ih =>
    have ⟨hx, hy, hz⟩ := hb 0 (by omega)
    obtain ⟨hr,hq⟩ := split361 h (by simpa using hx) (by simpa using hy) (by simpa using hz)
    intro i hi
    cases i with
    | zero => simpa using hr
    | succ i =>
      simp only [block_succ]
      exact ih hq (fun j hj => by simpa only [block_succ] using hb (j+1) (by omega)) i (by omega)

theorem eq_of_blocks {x y k : ℕ} (hx : x < 361^k) (hy : y < 361^k)
    (hb : ∀ i < k, block x i = block y i) : x = y := by
  induction k generalizing x y with
  | zero => simp at hx hy; omega
  | succ k ih =>
    have hr := hb 0 (by omega)
    simp only [block_zero] at hr
    rw [pow_succ] at hx hy
    have hq := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 361)).2 hx)
      ((Nat.div_lt_iff_lt_mul (by decide : 0 < 361)).2 hy)
      (fun j hj => by simpa only [block_succ] using hb (j+1) (by omega))
    omega

theorem eq_of_ap_blocks {x y z k : ℕ} (hx : x < 361^k) (hz : z < 361^k)
    (h : x+z = 2*y)
    (hb : ∀ i < k, block x i ≤ 180 ∧ block y i ≤ 180 ∧ block z i ≤ 180)
    (hf : ∀ i < k, block x i + block z i = 2 * block y i → block x i = block z i) :
    x = z := eq_of_blocks hx hz (fun i hi => hf i hi (blocks_ap h hb i hi))

/-- Express a paired coordinate using the original base-19 digits. -/
theorem block_eq_digits (x i : ℕ) :
    block x i = 19 * (x / 19^(2*i+1) % 19) + (x / 19^(2*i) % 19) := by
  have hp : 361^i = (19:ℕ)^(2*i) := by rw [pow_mul]; norm_num
  rw [block, hp, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

end E142Digits

namespace E142Fiber

def digits : Finset ℕ := {0, 1, 2, 4, 5, 7, 8, 9}

def isProgression (a b : Fin 19) : Prop :=
  a.val < b.val ∧ a.val ∈ digits ∧ b.val ∈ digits ∧ (2 * b.val - a.val) ∈ digits

instance (a b : Fin 19) : Decidable (isProgression a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def vertex (a b : Fin 19) : Fin 19 :=
  match a.val, b.val with
  | 0, 1 => 0
  | 0, 2 => 2
  | 0, 4 => 4
  | 1, 4 => 1
  | 1, 5 => 5
  | 2, 5 => 8
  | 5, 7 => 7
  | 7, 8 => 9
  | _, _ => 0

def endpoints (v : Fin 19) : Fin 19 × Fin 19 :=
  match v.val with
  | 0 => (0, 1)
  | 2 => (0, 2)
  | 4 => (0, 4)
  | 1 => (1, 4)
  | 5 => (1, 5)
  | 8 => (2, 5)
  | 7 => (5, 7)
  | 9 => (7, 8)
  | _ => (0, 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem vertex_certificate :
    ∀ a b : Fin 19, isProgression a b →
      (vertex a b).val ∈ ({a.val, b.val, 2 * b.val - a.val} : Finset ℕ) ∧
        endpoints (vertex a b) = (a, b) := by
  decide

def residue (a : ℕ) : Fin 19 := ⟨a % 19, Nat.mod_lt _ (by decide)⟩

theorem card_le_of_same_block
    (B : Finset ℕ) (E : Finset (ℕ × ℕ))
    (hB : ∀ b ∈ B, b % 19 ∈ digits)
    (hE : ∀ p ∈ E, 0 < p.2 ∧ p.1 ∈ B ∧ p.1 + p.2 ∈ B ∧
      p.1 + 2 * p.2 ∈ B ∧ p.1 / 19 = (p.1 + 2 * p.2) / 19) :
    E.card ≤ B.card := by
  let f (p : ℕ × ℕ) : ℕ :=
    19 * (p.1 / 19) + (vertex (residue p.1) (residue (p.1 + p.2))).val
  have data (p : ℕ × ℕ) (hp : p ∈ E) :
      f p ∈ B ∧ endpoints (residue (f p)) =
        (residue p.1, residue (p.1 + p.2)) ∧ f p / 19 = p.1 / 19 := by
    obtain ⟨ht, ha, hb, hc, hdiv⟩ := hE p hp
    have hmid : (p.1 + p.2) / 19 = p.1 / 19 := by omega
    have hre : 2 * ((p.1 + p.2) % 19) - p.1 % 19 = (p.1 + 2 * p.2) % 19 := by omega
    have hprog : isProgression (residue p.1) (residue (p.1 + p.2)) := by
      change p.1 % 19 < (p.1 + p.2) % 19 ∧ _ ∧ _ ∧ _
      refine ⟨by omega, hB _ ha, hB _ hb, ?_⟩
      change 2 * ((p.1 + p.2) % 19) - p.1 % 19 ∈ digits
      rw [hre]
      exact hB _ hc
    obtain ⟨hvertex, hinv⟩ := vertex_certificate _ _ hprog
    let v := vertex (residue p.1) (residue (p.1 + p.2))
    change 19 * (p.1 / 19) + v.val ∈ B ∧
      endpoints (residue (19 * (p.1 / 19) + v.val)) = _ ∧
      (19 * (p.1 / 19) + v.val) / 19 = p.1 / 19
    have hv := v.isLt
    have hmod : residue (19 * (p.1 / 19) + v.val) = v := by
      apply Fin.ext
      change (19 * (p.1 / 19) + v.val) % 19 = v.val
      omega
    refine ⟨?_, (congrArg endpoints hmod).trans hinv, by omega⟩
    change v.val ∈ ({p.1 % 19, (p.1 + p.2) % 19,
      2 * ((p.1 + p.2) % 19) - p.1 % 19} : Finset ℕ) at hvertex
    rw [hre] at hvertex
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvertex
    rcases hvertex with h | h | h
    · convert ha using 1
      omega
    · convert hb using 1
      omega
    · convert hc using 1
      omega
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    exact (data p hp).1
  · intro p hp q hq heq
    obtain ⟨_, hpRes, hpDiv⟩ := data p hp
    obtain ⟨_, hqRes, hqDiv⟩ := data q hq
    rw [heq] at hpRes hpDiv
    have hres := hpRes.symm.trans hqRes
    have h₁ : p.1 % 19 = q.1 % 19 :=
      congrArg Fin.val (congrArg Prod.fst hres)
    have h₂ : (p.1 + p.2) % 19 = (q.1 + q.2) % 19 :=
      congrArg Fin.val (congrArg Prod.snd hres)
    have hpEnd := (hE p hp).2.2.2.2
    have hqEnd := (hE q hq).2.2.2.2
    apply Prod.ext
    · omega
    · omega

theorem card_le_for_subset (B : Finset ℕ) (E : Finset (ℕ × ℕ))
    (hB : B ⊆ digits)
    (hE : ∀ p ∈ E, 0 < p.2 ∧ p.1 ∈ B ∧ p.1 + p.2 ∈ B ∧ p.1 + 2 * p.2 ∈ B) :
    E.card ≤ B.card := by
  have small : ∀ b ∈ B, b < 19 := by
    intro b hb
    have h := hB hb
    simp [digits] at h
    omega
  apply card_le_of_same_block B E
  · intro b hb
    rw [Nat.mod_eq_of_lt (small b hb)]
    exact hB hb
  · intro p hp
    obtain ⟨ht, ha, hb, hc⟩ := hE p hp
    refine ⟨ht, ha, hb, hc, ?_⟩
    have := small _ ha
    have := small _ hc
    omega

end E142Fiber

namespace E142

private def digitWords (U : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => (U.product (digitWords U k)).image fun p => p.1 + 361 * p.2

private theorem mem_digitWords (U : Finset ℕ) (k n : ℕ)
    (hn : n < 361 ^ k) (hd : ∀ i < k, (n / 361 ^ i) % 361 ∈ U) :
    n ∈ digitWords U k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    have he : n = 0 := by omega
    simp [digitWords, he]
  | succ k ih =>
    have hq : n / 361 < 361 ^ k := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      simpa only [pow_succ] using hn
    have hr : n % 361 ∈ U := by simpa using hd 0 (by omega)
    have htail : ∀ i < k, ((n / 361) / 361 ^ i) % 361 ∈ U := by
      intro i hi
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hd (i + 1) (by omega)
    apply Finset.mem_image.mpr
    exact ⟨(n % 361, n / 361), Finset.mem_product.mpr ⟨hr, ih _ hq htail⟩,
      Nat.mod_add_div n 361⟩

private theorem card_digitWords (U : Finset ℕ) (k : ℕ) :
    (digitWords U k).card ≤ U.card ^ k := by
  induction k with
  | zero => simp [digitWords]
  | succ k ih =>
    calc
      (digitWords U (k + 1)).card ≤ (U.product (digitWords U k)).card :=
        Finset.card_image_le
      _ = U.card * (digitWords U k).card := Finset.card_product _ _
      _ ≤ U.card * U.card ^ k := Nat.mul_le_mul_left _ ih
      _ = U.card ^ (k + 1) := (pow_succ' _ _).symm

theorem population_bound (U P A : Finset ℕ) (k h : ℕ)
    (ha : ∀ a ∈ A, a / h < 361 ^ k ∧ a % h ∈ P ∧
      ∀ i < k, (a / h / 361 ^ i) % 361 ∈ U) :
    A.card ≤ P.card * U.card ^ k := by
  let C := (P.product (digitWords U k)).image fun p => p.1 + h * p.2
  have hs : A ⊆ C := by
    intro a ha'
    obtain ⟨hq, hr, hd⟩ := ha a ha'
    apply Finset.mem_image.mpr
    exact ⟨(a % h, a / h), Finset.mem_product.mpr ⟨hr, mem_digitWords U k _ hq hd⟩,
      Nat.mod_add_div a h⟩
  calc
    A.card ≤ C.card := Finset.card_le_card hs
    _ ≤ (P.product (digitWords U k)).card := Finset.card_image_le
    _ = P.card * (digitWords U k).card := Finset.card_product _ _
    _ ≤ P.card * U.card ^ k := Nat.mul_le_mul_left _ (card_digitWords U k)

def pairedDigits (D : Finset ℕ) : Finset ℕ :=
  (D.product D).image fun p => 19 * p.1 + p.2

theorem card_pairedDigits_le (D : Finset ℕ) (hD : D.card ≤ 8) :
    (pairedDigits D).card ≤ 64 := by
  calc
    (pairedDigits D).card ≤ (D.product D).card := Finset.card_image_le
    _ = D.card * D.card := Finset.card_product _ _
    _ ≤ 64 := Nat.mul_le_mul hD hD

end E142

namespace E142
theorem coverage_scale {w u A B k : ℕ} (hw : 0<w) (hu : 8*w ≤ 19*u)
    (h : u^k*A ≤ w^k*B) : 8^k*A ≤ 19^k*B := by
  apply Nat.le_of_mul_le_mul_left (c:=w^k) _ (pow_pos hw _)
  calc
    _ = (8*w)^k*A := by rw [mul_pow]; ring
    _ ≤ (19*u)^k*A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu _)
    _ = 19^k*(u^k*A) := by rw [mul_pow]; ring
    _ ≤ 19^k*(w^k*B) := Nat.mul_le_mul_left _ h
    _ = _ := by ring
end E142

namespace E142

/-- Cubic budget for paired digits with an untreated terminal digit. The two
cases use (a,e,n)=(1,0,1) and (8,1,19), respectively. -/
theorem paired_budget (k a e n N A B T : ℕ)
    (hsize : A ≤ a*64^k) (hpop : 8^k*A ≤ 19^k*B)
    (herr : T ≤ e*B) (hN : n*361^k ≤ 2*N) (hcoeff : (1+e)*a ≤ n) :
    A^3*(B+T) ≤ 2*N*B^3 := by
  have h8 : 64^k=(8^k)^2 := by rw [← pow_mul, Nat.mul_comm k 2, pow_mul]; rfl
  have h19 : 361^k=(19^k)^2 := by rw [← pow_mul, Nat.mul_comm k 2, pow_mul]; rfl
  have h2 := Nat.pow_le_pow_left hpop 2
  have hc : (1+e)*A^3 ≤ 2*N*B^2 := calc
    _ = (1+e)*A*(A^2) := by ring
    _ ≤ (1+e)*(a*64^k)*(A^2) := by gcongr
    _ = ((1+e)*a)*((8^k*A)^2) := by rw [h8]; ring
    _ ≤ n*((19^k*B)^2) := Nat.mul_le_mul hcoeff h2
    _ = n*361^k*B^2 := by rw [h19]; ring
    _ ≤ 2*N*B^2 := Nat.mul_le_mul_right _ hN
  calc
    _ ≤ A^3*(B+e*B) := by gcongr
    _ = ((1+e)*A^3)*B := by ring
    _ ≤ (2*N*B^2)*B := Nat.mul_le_mul_right _ hc
    _ = _ := by ring

end E142

open Finset
namespace E142

def steps (B : Finset ℕ) (N : ℕ) :=
  (B ×ˢ Icc 1 N).filter fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B

/-- Pair up the high base-19 digits. At most one low digit is left untreated. -/
theorem chart (N k h : ℕ) (hh : h=1 ∨ h=19) (hN : h*361^k≤2*N)
    (A : Finset ℕ) (hne : A.Nonempty)
    (hA : ∀ x ∈ A, x/h < 361^k ∧ x%h ∈ alphabet ∧
      ∀ i<k, E142Digits.block (x/h) i ∈ pairs) :
    ∃ B ⊆ A, B.Nonempty ∧ A.card^3*(B.card+(steps B N).card) ≤ 2*N*B.card^3 := by
  classical
  let W := (univ : Finset (Fin 80))
  let C := fun i (w : Fin 80) => A.filter (fun x => kept w (E142Digits.block (x/h) i))
  have hc (i : ℕ) (hi : i<k) (x : ℕ) (hx : x∈A) :
      34 ≤ (W.filter (fun w => x∈C i w)).card := by
    simpa [C,W,hx] using mask_cover _ ((hA x hx).2.2 i hi)
  let S := fun i w => if i<k then C i w else A
  have hc' (i : ℕ) (x : ℕ) (hx : x∈A) : 34 ≤ (W.filter (fun w => x∈S i w)).card := by
    by_cases hi : i<k
    · simpa [S,hi] using hc i hi x hx
    · simp [W,S,hi,hx]
  obtain ⟨f,B,hBA,hB,hnum⟩ := tensor_cover W (by simp [W]) S A 34 hc' k
  have hcover : 8^k*A.card ≤ 19^k*B.card := by
    have hnum' : 34^k*A.card ≤ 80^k*B.card := by simpa [W] using hnum
    exact coverage_scale (by decide : 0<80) (by decide : 8*80≤19*34) hnum'
  have hpos : 0<B.card := by
    by_contra! hz
    have hzero : B.card=0 := by omega
    rw [hzero,mul_zero] at hcover
    exact (not_lt_of_ge hcover) (Nat.mul_pos (by positivity) (card_pos.mpr hne))
  have hkept {x} (hx : x∈B) {i} (hi : i<k) : kept (f i) (E142Digits.block (x/h) i) := by
    have H := hB i hi hx
    simpa [S,C,hi,hBA hx] using H
  have hequal {x y z : ℕ} (hx : x∈B) (hy : y∈B) (hz : z∈B)
      (he : x+z=2*y) : x/h=z/h := by
    have X := hA x (hBA hx)
    have Y := hA y (hBA hy)
    have Z := hA z (hBA hz)
    apply E142Digits.eq_of_ap_blocks (y := y/h) X.1 Z.1
    · rcases hh with rfl | rfl
      · simpa using he
      · exact (E142Digits.split19 he (letter_small _ X.2.1) (letter_small _ Y.2.1)
          (letter_small _ Z.2.1)).2
    · intro i hi
      exact ⟨pair_small _ (X.2.2 i hi), pair_small _ (Y.2.2 i hi),pair_small _ (Z.2.2 i hi)⟩
    · intro i hi
      exact mask_free (f i) (X.2.2 i hi) (Y.2.2 i hi) (Z.2.2 i hi)
        (hkept hx hi) (hkept hy hi) (hkept hz hi)
  refine ⟨B,hBA,card_pos.mp hpos,?_⟩
  have hm {a t : ℕ} (hp : (a,t)∈steps B N) :
      0<t ∧ a∈B ∧ a+t∈B ∧ a+2*t∈B := by
    obtain ⟨hh',ha,hb⟩ := mem_filter.mp hp
    exact ⟨(mem_Icc.mp (mem_product.mp hh').2).1,(mem_product.mp hh').1,ha,hb⟩
  rcases hh with rfl | rfl
  · have hbound := population_bound pairs {0} A k 1 (by
        intro a ha
        exact ⟨(hA a ha).1,by simp [Nat.mod_one],(hA a ha).2.2⟩)
    have hem : steps B N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨a,t⟩ hp
      obtain ⟨ht,hx,hy,hz⟩ := hm hp
      have he := hequal hx hy hz (by omega)
      simp at he
      omega
    apply paired_budget k 1 0 1 N A.card B.card (steps B N).card
      (by simpa [pairs_size] using hbound) hcover (by simp [hem]) hN (by decide)
  · have hbound := population_bound pairs alphabet A k 19 (by exact hA)
    have ht := E142Fiber.card_le_of_same_block B (steps B N)
      (fun b hb => (hA b (hBA hb)).2.1) (by
        rintro ⟨a,t⟩ hp
        obtain ⟨ht,hx,hy,hz⟩ := hm hp
        exact ⟨ht,hx,hy,hz,hequal hx hy hz (by omega)⟩)
    have h8 : alphabet.card=8 := by decide
    apply paired_budget k 8 1 19 N A.card B.card (steps B N).card
      (by simpa [pairs_size,h8] using hbound) hcover (by simpa using ht) hN (by decide)

end E142

namespace E142
open Finset

theorem steps_shift (B : Finset ℕ) (N : ℕ) :
    steps (B.image Nat.succ) N = (steps B N).image (fun p => (p.1+1,p.2)) := by
  ext ⟨a,t⟩
  constructor
  · intro hp
    obtain ⟨hh,hm,he⟩ := mem_filter.mp hp
    obtain ⟨ha,ht⟩ := mem_product.mp hh
    obtain ⟨b,hb,hba⟩ := mem_image.mp ha
    obtain ⟨c,hc,hca⟩ := mem_image.mp hm
    obtain ⟨d,hd,hda⟩ := mem_image.mp he
    change b+1=a at hba
    change c+1=a+t at hca
    change d+1=a+2*t at hda
    exact mem_image.mpr ⟨(b,t),mem_filter.mpr ⟨mem_product.mpr ⟨hb,ht⟩,
      (show b+t=c by omega) ▸ hc,(show b+2*t=d by omega) ▸ hd⟩,Prod.ext hba rfl⟩
  · intro hp
    obtain ⟨⟨b,u⟩,hb,he⟩ := mem_image.mp hp
    change (b+1,u)=(a,t) at he
    cases he
    obtain ⟨hh,hm,he⟩ := mem_filter.mp hb
    obtain ⟨ha,ht⟩ := mem_product.mp hh
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image.mpr ⟨b,ha,rfl⟩,ht⟩,
      mem_image.mpr ⟨b+t,hm,by dsimp; omega⟩,
      mem_image.mpr ⟨b+2*t,he,by dsimp; omega⟩⟩

/-- A certificate at the positions 1+x in the ambient interval, in the format of the desk step. -/
theorem translated_chart (N k h : ℕ) (hh : h=1 ∨ h=19) (hN : h*361^k≤2*N)
    (A : Finset ℕ) (hne : A.Nonempty) (hpos : A ⊆ Icc 1 N)
    (hA : ∀ x ∈ A, (x-1)/h < 361^k ∧ (x-1)%h ∈ alphabet ∧
      ∀ i<k, E142Digits.block ((x-1)/h) i ∈ pairs) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ×ℕ)),
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        c a=c (a+t) → c (a+t)=c (a+2*t) → (a,t)∈E) ∧
      A.card^3*q^2*(B.card+E.card) ≤ 2*N*B.card^3 := by
  let A₀ := A.image (fun x => x-1)
  have hAeq : A₀.image Nat.succ=A := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      simpa [show z-1+1=z by have := (mem_Icc.mp (hpos hz)).1; omega] using hz
    · intro hx
      have h := (mem_Icc.mp (hpos hx)).1
      exact mem_image.mpr ⟨x-1,mem_image.mpr ⟨x,hx,rfl⟩,by omega⟩
  obtain ⟨B,hBA,hB,hcost⟩ := chart N k h hh hN A₀ (hne.image _) (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact hA a ha)
  have hsub : B.image Nat.succ ⊆ A := hAeq ▸ image_subset_image hBA
  refine ⟨B.image Nat.succ,hsub,hB.image _,1,fun _ => 0,steps (B.image Nat.succ) N,?_,?_⟩
  · intro a t ht ha hmid hend _ _
    have hu := (mem_Icc.mp (hpos (hsub hend))).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_Icc.mpr ⟨ht,by omega⟩⟩,hmid,hend⟩
  · have ca : A.card=A₀.card := hAeq ▸ card_image_of_injective _ Nat.succ_injective
    have cb := card_image_of_injective B Nat.succ_injective
    have ce : (steps (B.image Nat.succ) N).card ≤ (steps B N).card := by
      rw [steps_shift]
      exact card_image_le
    simp only [ca,cb,one_pow,mul_one]
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left ce _)).trans hcost

end E142

namespace E142Lower

/-- The obstruction has optimal integer budget exactly two. -/
theorem example_exact : IsLeast {K : ℕ | extraction K} 2 := by
  constructor
  · refine ⟨ambient, Finset.Subset.refl _, by decide, 1, fun _ => 0, progressions ambient, ?_, ?_⟩
    · intro a t ht ha hm he _ _
      have h := (Finset.mem_Icc.mp (ambient_subset he)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,Finset.mem_Icc.mpr ⟨ht,by omega⟩⟩,hm,he⟩
    · decide
  · exact fun _ h => extraction_cost h

end E142Lower
