import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3
import Mathlib

-- Credit: @William7743
/-
Binary Legendre pairs for the residual branch of @rothsa's reduction.
The two extra rows and columns border two cyclic cores. Each nonzero
shift contributes -2, cancelled by the two border entries. For columns
in different halves, the substitution i ↦ k-j-i cancels the mixed sums.

H1 is proved here. The three small orders are unconditional. For the
certificates, bit i of each integer encodes the sign at residue i, with
1 meaning +1. The kernel checks both sums and every nonzero shift.
Sources of the sequences, in order:
* 77: Turner, Kotsireas, Bulutoglu and Geyer, arXiv:2101.10918, Table 1.
* 85: Kotsireas, Koutschan, Bulutoglu and Turner, RICAM Report 2022-05,
  section 4, first pair of blocks of size 42 (negative entries).
* 93: Balonin and Đoković, arXiv:2010.02829, p. 3, the two unions of
  H-orbits for v = 93 (negative entries).

H2 still asks for binary Legendre pairs at the larger residual lengths.
It is a sufficient condition and could be stronger than the parent.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1
open Hadamard Matrix Finset
open scoped Classical

/-- Two normalized binary sequences with complementary periodic correlations
give a Hadamard matrix with a border of width two. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (a b : ZMod n → ℤ),
    (∀ i, a i = 1 ∨ a i = -1) → (∀ i, b i = 1 ∨ b i = -1) →
    (∑ i, a i) = 1 → (∑ i, b i) = 1 →
    (∀ d : ZMod n, d ≠ 0 → (∑ i, (a i * a (i+d) + b i * b (i+d))) = -2) →
    ∃ M, IsHadamard' (n := 2 * (n+1)) M

/-- Open restricted Legendre pair problem for the remaining lengths. -/
def H2 : Prop :=
  ∀ k : ℕ, 47 < k → Odd k → ¬ IsPrimePow (4*k-1) → ¬ IsPrimePow (2*k-1) →
    (¬ ∃ q : ℕ, IsPrimePow q ∧ IsPrimePow (q+2) ∧ q % 4 = 1 ∧ 4*k = (q+1)^2) →
    ∀ [NeZero (2*k-1)], ∃ a b : ZMod (2*k-1) → ℤ,
      (∀ i, a i = 1 ∨ a i = -1) ∧ (∀ i, b i = 1 ∨ b i = -1) ∧
      (∑ i, a i) = 1 ∧ (∑ i, b i) = 1 ∧
      ∀ d : ZMod (2*k-1), d ≠ 0 → (∑ i, (a i * a (i+d) + b i * b (i+d))) = -2

theorem of_columns {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
    (hc : Fintype.card ι = N) (col : ι → ι → ℤ)
    (sign : ∀ j i, col j i = 1 ∨ col j i = -1)
    (orth : ∀ j k, j ≠ k → (∑ i, col j i * col k i) = 0) :
    ∃ M, IsHadamard' (n := N) M := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (col (e j) (e i) : ℝ)
  refine ⟨M, ?_, ?_⟩
  · intro i j
    rcases sign (e j) (e i) with h | h <;> simp [M, h]
  · ext j k
    rw [mul_apply, Matrix.natCast_apply]
    simp only [transpose_apply, M, of_apply]
    by_cases h : j = k
    · subst k
      have sq (i : Fin N) : (col (e j) (e i) : ℝ) * (col (e j) (e i) : ℝ) = 1 := by
        rcases sign (e j) (e i) with g | g <;> simp [g]
      simp [sq]
    · rw [if_neg h]
      have z : (∑ i : Fin N, col (e j) (e i) * col (e k) (e i)) = 0 :=
        (e.sum_comp (fun x => col (e j) x * col (e k) x)).trans
          (orth _ _ (e.injective.ne h))
      exact_mod_cast z

theorem mixed {n : ℕ} [NeZero n] (a b : ZMod n → ℤ) (j k : ZMod n) :
    (∑ i, a (i+j) * b (k-i)) = ∑ i, b (i+j) * a (k-i) := by
  apply Fintype.sum_equiv (Equiv.subLeft (k-j))
  intro i
  change a (i+j) * b (k-i) = b (k-j-i+j) * a (k-(k-j-i))
  rw [show k-j-i+j = k-i by abel, show k-(k-j-i) = i+j by abel, mul_comm]

theorem shifted {n : ℕ} [NeZero n] {a b : ZMod n → ℤ}
    (corr : ∀ d : ZMod n, d ≠ 0 → (∑ i, (a i * a (i+d) + b i * b (i+d))) = -2)
    (e : Equiv.Perm (ZMod n)) {j k : ZMod n} (hne : j ≠ k) :
    (∑ i, a (e i+j) * a (e i+k)) + (∑ i, b (e i+j) * b (e i+k)) = -2 := by
  rw [← sum_add_distrib]
  refine Eq.trans ?_ (corr (k-j) (sub_ne_zero.mpr (Ne.symm hne)))
  apply Fintype.sum_equiv (e.trans (Equiv.addRight j))
  intro i
  simp only [Equiv.trans_apply, Equiv.coe_addRight]
  rw [show e i+j+(k-j) = e i+k by abel]

theorem legendre_construction : H1 := by
  intro n _ a b ha hb sa sb corr
  let I := Option (ZMod n) ⊕ Option (ZMod n)
  let v (s t : ℤ) (f g : ZMod n → ℤ) : I → ℤ :=
    Sum.elim (fun i => i.elim s f) (fun i => i.elim t g)
  let col : I → I → ℤ := Sum.elim
    (fun j => j.elim (v (-1) (-1) (fun _ => 1) (fun _ => 1))
      (fun k => v 1 1 (fun i => a (i+k)) (fun i => b (i+k))))
    (fun j => j.elim (v (-1) 1 (fun _ => 1) (fun _ => -1))
      (fun k => v 1 (-1) (fun i => b (k-i)) (fun i => -a (k-i))))
  have card : Fintype.card I = 2*(n+1) := by
    simp only [I, Fintype.card_sum, Fintype.card_option, ZMod.card, two_mul]
  refine of_columns card col ?_ ?_
  · rintro (j|j) (i|i) <;> cases j <;> cases i <;>
      simp [col, v, ha, hb]
    grind
  · have dot (s t u w : ℤ) (f g r l : ZMod n → ℤ) :
        (∑ i, v s t f g i * v u w r l i) =
          s*u + (∑ i, f i * r i) + (t*w + (∑ i, g i * l i)) := by
      simp [I, v, Fintype.sum_sum_type, Fintype.sum_option]
    have sa' (j : ZMod n) : (∑ i, a (i+j)) = 1 := (Equiv.sum_comp (Equiv.addRight j) a).trans sa
    have sb' (j : ZMod n) : (∑ i, b (i+j)) = 1 := (Equiv.sum_comp (Equiv.addRight j) b).trans sb
    have sa'' (j : ZMod n) : (∑ i, a (j-i)) = 1 := ((Equiv.subLeft j).sum_comp a).trans sa
    have sb'' (j : ZMod n) : (∑ i, b (j-i)) = 1 := ((Equiv.subLeft j).sum_comp b).trans sb
    have left (j k : ZMod n) (h : j ≠ k) :
        (∑ i, a (i+j) * a (i+k)) + (∑ i, b (i+j) * b (i+k)) = -2 :=
      shifted corr (Equiv.refl _) h
    have right (j k : ZMod n) (h : j ≠ k) :
        (∑ i, a (j-i) * a (k-i)) + (∑ i, b (j-i) * b (k-i)) = -2 := by
      simpa only [Equiv.neg_apply, sub_eq_neg_add] using shifted corr (Equiv.neg _) h
    have swap (j k : ZMod n) :
        (∑ i, b (j-i) * a (i+k)) = ∑ i, a (j-i) * b (i+k) := by
      simpa only [mul_comm] using mixed a b k j
    rintro (j|j) (k|k) h <;> cases j <;> cases k <;>
      simp [I] at h <;>
      simp [col, dot, sa', sb', sa'', sb'', sum_neg_distrib] <;>
      first | contradiction | linarith [left _ _ h] | linarith [right _ _ h] |
        (rw [mixed]; ring) | (rw [swap]; ring) | ring

theorem sum_values (n : ℕ) [NeZero n] (f : ℕ → ℤ) :
    (∑ i : ZMod n, f i.val) = ((List.range n).map f).sum := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, Finset.sum_range]
  symm
  apply Fintype.sum_equiv (ZMod.finEquiv n).toEquiv
  intro i
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem checked_pair (build : H1) (n : ℕ) [NeZero n] (A B : ℕ)
    (h : let a := fun i : ℕ => if Nat.testBit A i then (1:ℤ) else -1
         let b := fun i : ℕ => if Nat.testBit B i then (1:ℤ) else -1
         ((List.range n).map a).sum = 1 ∧ ((List.range n).map b).sum = 1 ∧
         ((List.range n).all fun k => k == 0 ||
           ((List.range n).map fun i => a i * a ((i+k)%n) + b i * b ((i+k)%n)).sum == -2) = true) :
    ∃ M, IsHadamard' (n := 2 * (n+1)) M := by
  let a := fun i : ℕ => if Nat.testBit A i then (1:ℤ) else -1
  let b := fun i : ℕ => if Nat.testBit B i then (1:ℤ) else -1
  refine build n (fun i => a i.val) (fun i => b i.val)
    (fun i => by simp only [a]; split <;> simp) (fun i => by simp only [b]; split <;> simp)
    ((sum_values n a).trans h.1) ((sum_values n b).trans h.2.1) ?_
  intro d hd
  have hit := List.all_eq_true.mp h.2.2 d.val (List.mem_range.mpr d.val_lt)
  have hn : d.val ≠ 0 := fun e => hd ((ZMod.val_injective n) (by simpa using e))
  rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hit
  simp only [ZMod.val_add]
  exact (sum_values n (fun i => a i * a ((i+d.val)%n) + b i * b ((i+d.val)%n))).trans
    (hit.resolve_left hn)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem order_156 : ∃ M, IsHadamard' (n := 156) M :=
  checked_pair legendre_construction 77 78138843703530663639402 111428352709336589956710 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem order_172 : ∃ M, IsHadamard' (n := 172) M :=
  checked_pair legendre_construction 85 31222855179666728346929799 26325977333183609901353435 (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem order_188 : ∃ M, IsHadamard' (n := 188) M :=
  checked_pair legendre_construction 93 7367606947058444186372410064 5139179405434162290556101956 (by decide +kernel)

theorem small_orders (k : ℕ) (hk : k ≤ 47) (ho : Odd k)
    (h23 : k ≠ 23) (h29 : k ≠ 29)
    (h4 : ¬ IsPrimePow (4*k-1)) (h2 : ¬ IsPrimePow (2*k-1)) :
    ∃ M, IsHadamard' (n := 4*k) M := by
  have tab : ∀ x : Fin 48, x.val % 2 = 1 → x.val ≠ 23 → x.val ≠ 29 →
      (4*x.val-1).Prime ∨ (2*x.val-1).Prime ∨ x.val = 13 ∨ x.val = 25 ∨
        x.val = 39 ∨ x.val = 43 ∨ x.val = 47 := by decide +kernel
  have e := tab ⟨k, by omega⟩ (Nat.odd_iff.mp ho) h23 h29
  change (4*k-1).Prime ∨ (2*k-1).Prime ∨ k = 13 ∨ k = 25 ∨ k = 39 ∨ k = 43 ∨ k = 47 at e
  rcases e with h | h | rfl | rfl | rfl | rfl | rfl
  · exact (h4 h.isPrimePow).elim
  · exact (h2 h.isPrimePow).elim
  · exact (h2 ((isPrimePow_nat_iff _).mpr ⟨5,2,by norm_num,by decide,by decide⟩)).elim
  · exact (h2 ((isPrimePow_nat_iff _).mpr ⟨7,2,by norm_num,by decide,by decide⟩)).elim
  · exact order_156
  · exact order_172
  · exact order_188

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3.H2 := by
  intro build pairs k ho h23 h29 h4 h2 ht
  by_cases hk : k ≤ 47
  · exact small_orders k hk ho h23 h29 h4 h2
  have : NeZero (2*k-1) := ⟨by omega⟩
  obtain ⟨a,b,ha,hb,sa,sb,corr⟩ := pairs k (by omega) ho h4 h2 ht
  rw [show 4*k = 2*(2*k-1+1) by omega]
  exact build _ a b ha hb sa sb corr

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R3_H2_R1

