import OMAReductions.R_oeis_a285493_R1
import Mathlib

/-!
# Partial results on the greedy midpoint sequence A285493

For a fixed positive candidate v, a diagonal obstruction at time n has indices
j < r < n with j+n=2r and a(j)+v=2a(r).  Each such n needs a distinct center r.
Among the positive shifted prefix heights a(r)-v, a terminal element of a
doubling chain cannot serve as a center. Chain length is at most logarithmic
in the maximum height, and the greedy rule bounds that height quadratically.

The theorem `diagonal_free_lower_bound` gives the resulting finite estimate.
If v is omitted, `unbounded_strict_obstructions` supplies collisions j<r<s<n
arbitrarily far out with both a(r)-v and a(s)-v arbitrarily large.
Surjectivity itself remains open. The last section constructs the sequence by
finite search and proves its specification and uniqueness on positive indices.

Upstream definitions: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a285493.lean
Sequence and tabulated terms: https://oeis.org/A285493
-/

open OMA.S_oeis_a285493

namespace OMA.A285493

private theorem collision_at_last {a : ℕ → ℕ} {n v p r s : ℕ}
    (hp : 1 ≤ p) (hpn : p ≤ n) (hrn : r ≤ n) (hsn : s ≤ n)
    (hindex : p + n = r + s)
    (hvalue : Function.update a n v p + Function.update a n v n =
      Function.update a n v r + Function.update a n v s)
    (hdistinct : ¬ ((p = r ∧ n = s) ∨ (p = s ∧ n = r))) :
    ∃ j r s, 0 < j ∧ j < r ∧ r ≤ s ∧ s < n ∧
      n + j = r + s ∧ v + a j = a r + a s := by
  have hrlt : r < n := by
    by_contra hn
    apply hdistinct
    right
    constructor <;> omega
  have hslt : s < n := by
    by_contra hn
    apply hdistinct
    left
    constructor <;> omega
  have hplt : p < n := by omega
  simp only [Function.update_self, Function.update_of_ne (ne_of_lt hplt),
    Function.update_of_ne (ne_of_lt hrlt), Function.update_of_ne (ne_of_lt hslt)] at hvalue
  rcases le_total r s with hrs | hsr
  · exact ⟨p, r, s, by omega, by omega, hrs, hslt, by omega,
      by simpa only [Nat.add_comm v (a p)] using hvalue⟩
  · exact ⟨p, s, r, by omega, by omega, hsr, hrlt, by omega,
      by simpa only [Nat.add_comm v (a p), Nat.add_comm (a s) (a r)] using hvalue⟩

/-- A failed update at the last index collides with a pair from the previous prefix. -/
theorem not_good_update_iff {a : ℕ → ℕ} {n v : ℕ} (hgood : Good (n - 1) a) :
    ¬ Good n (Function.update a n v) ↔
      ∃ j r s, 0 < j ∧ j < r ∧ r ≤ s ∧ s < n ∧
        n + j = r + s ∧ v + a j = a r + a s := by
  classical
  constructor
  · intro hbad
    unfold Good at hbad
    push Not at hbad
    rcases hbad with ⟨p, q, r, s, hp, hpn, hq, hqn, hr, hrn, hs, hsn,
      hindex, hvalue, hdistinct⟩
    have hne : ¬ ((p = r ∧ q = s) ∨ (p = s ∧ q = r)) := by
      push Not
      exact hdistinct
    by_cases hqeq : q = n
    · subst q
      exact collision_at_last hp hpn hrn hsn hindex hvalue hne
    by_cases hpeq : p = n
    · subst p
      apply collision_at_last hq hqn hrn hsn
      · simpa only [Nat.add_comm q n] using hindex
      · simpa only [Nat.add_comm (Function.update a n v q) (Function.update a n v n)]
          using hvalue
      · rintro (⟨hqr, hns⟩ | ⟨hqs, hnr⟩)
        exacts [hne (Or.inr ⟨hns, hqr⟩), hne (Or.inl ⟨hnr, hqs⟩)]
    by_cases hseq : s = n
    · subst s
      apply collision_at_last hr hrn hpn hqn hindex.symm hvalue.symm
      rintro (⟨hrp, hnq⟩ | ⟨hrq, hnp⟩)
      exacts [hne (Or.inl ⟨hrp.symm, hnq.symm⟩), hne (Or.inr ⟨hnp.symm, hrq.symm⟩)]
    by_cases hreq : r = n
    · subst r
      apply collision_at_last hs hsn hpn hqn
      · simpa only [Nat.add_comm s n] using hindex.symm
      · simpa only [Nat.add_comm (Function.update a n v s) (Function.update a n v n)]
          using hvalue.symm
      · rintro (⟨hsp, hnq⟩ | ⟨hsq, hnp⟩)
        exacts [hne (Or.inr ⟨hsp.symm, hnq.symm⟩), hne (Or.inl ⟨hnp.symm, hsq.symm⟩)]
    simp only [Function.update_of_ne hpeq, Function.update_of_ne hqeq,
      Function.update_of_ne hreq, Function.update_of_ne hseq] at hvalue
    exact False.elim (hne (hgood p q r s hp (by omega) hq (by omega)
      hr (by omega) hs (by omega) hindex hvalue))
  · rintro ⟨j, r, s, hj, hjr, hrs, hsn, hindex, hvalue⟩ hgood'
    have hvalue' : Function.update a n v n + Function.update a n v j =
        Function.update a n v r + Function.update a n v s := by
      simpa only [Function.update_self, Function.update_of_ne (show j ≠ n by omega),
        Function.update_of_ne (show r ≠ n by omega), Function.update_of_ne (ne_of_lt hsn)]
        using hvalue
    rcases hgood' n j r s (by omega) le_rfl hj (by omega)
      (by omega) (by omega) (by omega) (by omega) hindex hvalue' with ⟨hnr, _⟩ | ⟨hns, _⟩
    · omega
    · omega

end OMA.A285493


namespace OMA.A285493

open OMA.S_oeis_a285493
open scoped BigOperators

/-- The index pairs, encoded by (e=n-s) and (d=n-r), with each row
starting at the diagonal (d=e). -/
def collisionRows (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range ((n - 1) / 2)).sigma
    (fun e => Finset.range (n - 2 * (e + 1)))

/-- Previously used values and a finite superset of the positive collision values. -/
def bad (n : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  ((Finset.range (n - 1)).image (fun i => a (i + 1))) ∪
    ((collisionRows n).image (fun p =>
      a (n - (p.1 + 1 + p.2)) + a (n - (p.1 + 1)) -
        a (n - (2 * (p.1 + 1) + p.2))))

private theorem sum_collisionRows (n m : ℕ) (hm : 2 * m ≤ n) :
    (∑ e ∈ Finset.range m, (n - 2 * (e + 1))) + m * (m + 1) = m * n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hi := ih (by omega)
    have hs := Nat.sub_add_cancel hm
    nlinarith only [hi, hs]

theorem card_bad_le (n : ℕ) (a : ℕ → ℕ) :
    (bad n a).card ≤ (n - 1) + ((n - 1) / 2) * (n / 2) := by
  have hr : (collisionRows n).card = ((n - 1) / 2) * (n / 2) := by
    let m := (n - 1) / 2
    have hsum := sum_collisionRows n m (by dsimp [m]; omega)
    rw [collisionRows, Finset.card_sigma]
    simp only [Finset.card_range]
    change (∑ e ∈ Finset.range m, (n - 2 * (e + 1))) = m * (n / 2)
    by_cases hn : n = 0
    · subst n
      simp [m]
    have hd : n = (m + 1) + n / 2 := by dsimp [m]; omega
    have he : m * n = m * (m + 1) + m * (n / 2) :=
      calc
        m * n = m * ((m + 1) + n / 2) := congrArg (m * ·) hd
        _ = _ := Nat.mul_add ..
    omega
  calc
    _ ≤ ((Finset.range (n - 1)).image (fun i => a (i + 1))).card +
          ((collisionRows n).image (fun p =>
            a (n - (p.1 + 1 + p.2)) + a (n - (p.1 + 1)) -
              a (n - (2 * (p.1 + 1) + p.2)))).card := Finset.card_union_le _ _
    _ ≤ _ := by
      have h := Nat.add_le_add
        (Finset.card_image_le (f := fun i => a (i + 1)) (s := Finset.range (n - 1)))
        (Finset.card_image_le (f := fun p : Σ _ : ℕ, ℕ =>
          a (n - (p.1 + 1 + p.2)) + a (n - (p.1 + 1)) -
            a (n - (2 * (p.1 + 1) + p.2))) (s := collisionRows n))
      simpa only [Finset.card_range, hr] using h

/-- Every candidate outside the finite set is unused and preserves midpoint-distinctness. -/
theorem admissible_of_not_mem_bad {a : ℕ → ℕ} {n v : ℕ}
    (hgood : Good (n - 1) a) (hv : v ∉ bad n a) :
    (∀ m, 1 ≤ m → m < n → a m ≠ v) ∧ Good n (Function.update a n v) := by
  constructor
  · intro m hm hmn heq
    apply hv
    apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    exact ⟨m - 1, Finset.mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hm]⟩
  · by_contra h
    obtain ⟨j, r, s, hj, hjr, hrs, hsn, hind, hval⟩ :=
      (not_good_update_iff hgood).mp h
    let e := n - s - 1
    let d := s - r
    have he : e < (n - 1) / 2 := by dsimp [e]; omega
    have hd : d < n - 2 * (e + 1) := by dsimp [e, d]; omega
    have h₁ : n - (e + 1 + d) = r := by dsimp [e, d]; omega
    have h₂ : n - (e + 1) = s := by dsimp [e]; omega
    have h₃ : n - (2 * (e + 1) + d) = j := by dsimp [e, d]; omega
    apply hv
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨e, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr he, Finset.mem_range.mpr hd⟩, ?_⟩
    change a (n - (e + 1 + d)) + a (n - (e + 1)) -
      a (n - (2 * (e + 1) + d)) = v
    rw [h₁, h₂, h₃]
    omega

/-- A prefix of length `n - 1` can obstruct at most `(n - 1) + ⌊(n - 1)^2/4⌋`
positive choices. -/
theorem value_le_half_product {a : ℕ → ℕ} (ha : Spec a) {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ n + ((n - 1) / 2) * (n / 2) := by
  let cap := n + ((n - 1) / 2) * (n / 2)
  have hgood : Good (n - 1) a := by
    by_cases h : 1 ≤ n - 1
    · exact (ha _ h).2.2.1
    · intro p q r s hp hpn
      omega
  have hv : ∃ v ∈ Finset.Icc 1 cap, v ∉ bad n a := by
    by_contra! h
    have hc := Finset.card_le_card h
    rw [Nat.card_Icc] at hc
    have hb := card_bad_le n a
    dsimp [cap] at hc
    omega
  obtain ⟨v, hv, hvb⟩ := hv
  obtain ⟨hvpos, hvcap⟩ := Finset.mem_Icc.mp hv
  obtain ⟨hused, hg⟩ := admissible_of_not_mem_bad hgood hvb
  exact ((ha n hn).2.2.2 v hvpos hused hg).trans hvcap

/-- A floor-square version of the finite candidate bound. -/
theorem value_le_floor_square {a : ℕ → ℕ} (ha : Spec a) {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ n + (n - 1)^2 / 4 := by
  apply (value_le_half_product ha hn).trans
  apply Nat.add_le_add_left
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  let p := (n - 1) / 2
  let q := n / 2
  have hs : p + q = n - 1 := by dsimp [p, q]; omega
  have hi : (p : ℤ) * (q : ℤ) * 4 ≤ ((p : ℤ) + (q : ℤ)) ^ 2 := by
    nlinarith only [sq_nonneg ((p : ℤ) - (q : ℤ))]
  change p * q * 4 ≤ (n - 1) ^ 2
  calc
    p * q * 4 ≤ (p + q) ^ 2 := by exact_mod_cast hi
    _ = _ := congrArg (· ^ 2) hs

theorem value_le_quadratic {a : ℕ → ℕ} (ha : Spec a) {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ n^2 + n + 1 := by
  have h₁ : (n - 1) / 2 ≤ n := by omega
  have h₂ : n / 2 ≤ n := by omega
  have hp := Nat.mul_le_mul h₁ h₂
  have hb := value_le_half_product ha hn
  rw [pow_two]
  omega

end OMA.A285493


theorem dyadic_chain_card_bound (S : Finset ℕ) (L : ℕ)
    (hpos : ∀ x ∈ S, 0 < x) (hbound : ∀ x ∈ S, x < 2 ^ L) :
    S.card ≤ (S.filter (fun x => 2 * x ∉ S)).card * L := by
  classical
  have hterminal : ∀ n x : ℕ, x ∈ S → 2 ^ L - x = n →
      ∃ y ∈ S, 2 * y ∉ S ∧ ∃ k : ℕ, y = 2 ^ k * x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hn
      by_cases hd : 2 * x ∈ S
      · have hp := hpos x hx
        have hb := hbound (2 * x) hd
        have hlt : 2 ^ L - 2 * x < n := by omega
        obtain ⟨y, hy, hy', k, rfl⟩ := ih _ hlt (2 * x) hd rfl
        exact ⟨_, hy, hy', k + 1, by rw [pow_succ, Nat.mul_assoc]⟩
      · exact ⟨x, hx, hd, 0, by simp⟩
  let roots := S.filter (fun x => 2 * x ∉ S)
  let decode : ℕ × ℕ → ℕ := fun p => p.1 / 2 ^ p.2
  have hcover : S ⊆ (roots.product (Finset.range L)).image decode := by
    intro x hx
    obtain ⟨y, hy, ht, k, hEq⟩ := hterminal _ x hx rfl
    have hk : k < L := by
      by_contra! hle
      have hpow : 2 ^ L ≤ 2 ^ k := by
        gcongr
        omega
      have hmul : 2 ^ k ≤ y := by
        rw [hEq]
        exact Nat.le_mul_of_pos_right _ (hpos x hx)
      exact (not_le_of_gt (hbound y hy)) (hpow.trans hmul)
    refine Finset.mem_image.mpr ⟨(y,k), Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr hk⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hy, ht⟩
    · change y / 2 ^ k = x
      rw [hEq, Nat.mul_comm]
      exact Nat.mul_div_cancel x (by positivity)
  calc
    S.card ≤ ((roots.product (Finset.range L)).image decode).card :=
      Finset.card_le_card hcover
    _ ≤ (roots.product (Finset.range L)).card := Finset.card_image_le
    _ = roots.card * L := by
      change (roots ×ˢ Finset.range L).card = roots.card * L
      rw [Finset.card_product, Finset.card_range]

/-! A permanently omitted value forces inverted additive triples arbitrarily far in both coordinates. -/
namespace OMA.A285493

open OMA.S_oeis_a285493 Filter

theorem values_escape {a : ℕ → ℕ} (h : Spec a) (B : ℕ) :
    ∃ T, ∀ n ≥ T, B < a n := by
  have inj : Function.Injective (fun n : ℕ => a (n+1)) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact False.elim ((h (j+1) (by omega)).2.1 (i+1) (by omega) (by omega) hij)
    · exact heq
    · exact False.elim ((h (i+1) (by omega)).2.1 (j+1) (by omega) (by omega) hij.symm)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (inj.nat_tendsto_atTop.eventually (eventually_gt_atTop B))
  refine ⟨T+1, ?_⟩
  intro n hn
  rcases n with _ | n
  · omega
  · exact hT n (by omega)

private theorem prefix_good {a : ℕ → ℕ} (h : Spec a) (k : ℕ) : Good k a := by
  by_cases hk : 1 ≤ k
  · exact (h k hk).2.2.1
  · intro p q r s hp hp'; omega

theorem forced_collision {a : ℕ → ℕ} (h : Spec a) {n v : ℕ}
    (hn : 1 ≤ n) (hv : 0 < v) (hlarge : v < a n) (hnew : ∀ k, 1 ≤ k → k < n → a k ≠ v) :
    ∃ j r s, 0 < j ∧ j < r ∧ r ≤ s ∧ s < n ∧ n+j = r+s ∧ v+a j = a r+a s := by
  apply (not_good_update_iff (prefix_good h (n-1))).mp
  intro hgood
  exact hlarge.not_ge ((h n hn).2.2.2 v hv hnew hgood)

theorem tail_shadow_of_omission {a : ℕ → ℕ} (h : Spec a) {v : ℕ}
    (hv : 0 < v) (homit : ∀ n, 0 < n → a n ≠ v) (B : ℕ) :
    ∃ N, ∀ n ≥ N, ∃ j r s x y : ℕ,
      B < j ∧ j < r ∧ r ≤ s ∧ s < n ∧ n+j = r+s ∧
      B < x ∧ B < y ∧ a r = v+x ∧ a s = v+y ∧ a j = v+x+y := by
  obtain ⟨T,hT⟩ := values_escape h (v+B)
  let J := max B T
  let M := (Finset.range (J+1)).sup a
  obtain ⟨U,hU⟩ := values_escape h (v+M)
  refine ⟨2*U+T+1, ?_⟩
  intro n hn
  obtain ⟨j,r,s,hj,hjr,hrs,hs,heq,hval⟩ :=
    forced_collision h (by omega : 1 ≤ n) hv (by have := hT n (by omega); omega)
      (fun k hk _ => homit k hk)
  have hjJ : J < j := by
    by_contra! hsmall
    have hle : a j ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : j < J+1))
    have hsu := hU s (by omega)
    omega
  have hcut : B ≤ J := le_max_left _ _
  have htcut : T ≤ J := le_max_right _ _
  have hrval := hT r (by omega)
  have hsval := hT s (by omega)
  exact ⟨j,r,s,a r-v,a s-v,by omega,hjr,hrs,hs,heq,by omega,by omega,by omega,by omega,by omega⟩

end OMA.A285493

/-! Counting indices which cannot be blocked by a repeated midpoint partner. -/
namespace OMA.A285493
open OMA.S_oeis_a285493

def Diagonal (a : ℕ → ℕ) (v n : ℕ) : Prop :=
  ∃ r j, 0 < j ∧ j < r ∧ r < n ∧ n+j = r+r ∧ v+a j = a r+a r

private theorem inj_pos {a : ℕ → ℕ} (h : Spec a) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) (he : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact ((h j hj).2.1 i hi hlt he).elim
  · exact heq
  · exact ((h i hi).2.1 j hj hgt he.symm).elim

noncomputable def freeSteps (a : ℕ → ℕ) (v N : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc 1 N).filter (fun n => ¬ Diagonal a v n)

theorem count_free_of_rays {a : ℕ → ℕ} (ha : Spec a) (v N L : ℕ)
    (hL : N^2+N+1 < 2^L)
    (hray : ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) → (∀ x ∈ S, x < 2^L) →
      S.card ≤ (S.filter (fun x => 2*x ∉ S)).card * L) :
    N ≤ v + (freeSteps a v N).card * L := by
  classical
  let P := Finset.Icc 1 N
  let E := P.filter (fun i => v < a i)
  let S := E.image (fun i => a i-v)
  let R := S.filter (fun x => 2*x ∉ S)
  let D := P.filter (Diagonal a v)
  let center (n : ℕ) := if h : Diagonal a v n then h.choose else 0
  have cent {n} (hn : Diagonal a v n) : ∃ j, 0 < j ∧ j < center n ∧ center n < n ∧
      n+j = center n+center n ∧ v+a j = a (center n)+a (center n) := by
    simpa only [center,dif_pos hn] using hn.choose_spec
  have csub : D.image center ⊆ P := by
    intro r hr
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hn
    obtain ⟨j,hj,hjr,hrn,-,-⟩ := cent hd
    exact Finset.mem_Icc.mpr ⟨by omega,hrn.le.trans (Finset.mem_Icc.mp hp).2⟩
  have cinj : Set.InjOn center (D : Set ℕ) := by
    intro n hn m hm hsame
    obtain ⟨j,hj,_,_,hnj,hav⟩ := cent (Finset.mem_filter.mp hn).2
    obtain ⟨k,hk,_,_,hmk,hav'⟩ := cent (Finset.mem_filter.mp hm).2
    rw [hsame] at hnj hav
    have := inj_pos ha hj hk (show a j=a k by omega)
    omega
  have roots : R ⊆ (P \ D.image center).image (fun i => a i-v) := by
    intro x hx
    obtain ⟨hs,hroot⟩ := Finset.mem_filter.mp hx
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hrP,hrv⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_image.mpr ⟨r,Finset.mem_sdiff.mpr ⟨hrP,?_⟩,rfl⟩
    intro hbad
    obtain ⟨n,hn,he⟩ := Finset.mem_image.mp hbad
    obtain ⟨j,hj,hjr,_,_,hav⟩ := cent (Finset.mem_filter.mp hn).2
    rw [he] at hjr hav
    apply hroot
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hj,hjr.le.trans (Finset.mem_Icc.mp hrP).2⟩,by omega⟩,by omega⟩
  have hR : R.card ≤ (freeSteps a v N).card := by
    have h₁ := (Finset.card_le_card roots).trans Finset.card_image_le
    rw [Finset.card_sdiff_of_subset csub, Finset.card_image_of_injOn cinj] at h₁
    have hpartition := Finset.card_filter_add_card_filter_not (s := P) (p := Diagonal a v)
    change R.card ≤ (P.filter (fun n => ¬Diagonal a v n)).card
    change R.card ≤ P.card - (P.filter (Diagonal a v)).card at h₁
    omega
  have hS : S.card ≤ R.card * L := by
    apply hray
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      have := (Finset.mem_filter.mp hi).2
      omega
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hi',hiN⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
      have hcap := value_le_quadratic ha hi'
      have hpow : i^2 ≤ N^2 := Nat.pow_le_pow_left hiN 2
      omega
  have einj : Set.InjOn (fun i => a i - v) (E : Set ℕ) := by
    intro i hi j hj he
    obtain ⟨hiP, hiv⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjP, hjv⟩ := Finset.mem_filter.mp hj
    exact inj_pos ha (Finset.mem_Icc.mp hiP).1 (Finset.mem_Icc.mp hjP).1 (by dsimp at he; omega)
  have ecard : S.card = E.card := Finset.card_image_of_injOn einj
  let A := P.filter (fun i => ¬v<a i)
  have small : A.card ≤ v := by
    have subset : A.image a ⊆ Finset.Icc 1 v := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hiP,hv⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Icc.mpr ⟨(ha i (Finset.mem_Icc.mp hiP).1).1,by omega⟩
    have hinj : Set.InjOn a (A : Set ℕ) := fun i hi j hj =>
      inj_pos ha (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    simpa only [Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel] using Finset.card_le_card subset
  have hp : E.card + A.card = N := by
    simpa [P,E,A] using Finset.card_filter_add_card_filter_not (s := P) (p := fun i => v<a i)
  have := Nat.mul_le_mul_right L hR
  omega

end OMA.A285493

/-! Diagonal obstructions leave many opportunities for every fixed candidate. -/
namespace OMA.A285493
open OMA.S_oeis_a285493

theorem diagonal_free_lower_bound {a : ℕ → ℕ} (ha : Spec a) (v N : ℕ) :
    N ≤ v + (freeSteps a v N).card * ((N^2+N+1).log2+1) :=
  count_free_of_rays ha v N _ Nat.lt_log2_self (fun S => dyadic_chain_card_bound S _)

theorem exists_late_diagonal_free {a : ℕ → ℕ} (ha : Spec a) (v T : ℕ) :
    ∃ n ≥ T, ¬ Diagonal a v n := by
  classical
  let k := v+T+3
  let b := 2^(k+3)
  let N := b^2
  let L := 4*(k+3)+2
  have hb : 8*(k+1) ≤ b := by
    dsimp [b]; rw [pow_add]; have := Nat.lt_two_pow_self (n := k)
    norm_num; omega
  have hL : N^2+N+1 < 2^L := by
    have hpower : 2^L = b^4*4 := by
      dsimp [L,b]; rw [Nat.mul_comm 4 (k+3), pow_add, pow_mul]; norm_num
    rw [hpower]; dsimp [N]
    have hone : 1 ≤ b^2 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul hone hone, Nat.mul_le_mul_right (b^2) hone]
  have hcard := count_free_of_rays ha v N L hL (fun S => dyadic_chain_card_bound S L)
  by_contra! hall
  have hsub : freeSteps a v N ⊆ Finset.range T := by
    intro n hn
    have hfree := (Finset.mem_filter.mp (show n ∈ (Finset.Icc 1 N).filter _ from hn)).2
    exact Finset.mem_range.mpr (lt_of_not_ge fun h => hfree (hall n h))
  have hc : (freeSteps a v N).card ≤ T := by simpa using Finset.card_le_card hsub
  have hN : v+T*L < N := by
    have hsq := Nat.mul_le_mul hb hb
    dsimp [N,L,k] at *
    nlinarith only [hsq, Nat.zero_le (v*T),Nat.zero_le (v*v),Nat.zero_le (T*T),Nat.zero_le v,Nat.zero_le T]
  have := Nat.mul_le_mul_right L hc
  omega

theorem unbounded_strict_obstructions {a : ℕ → ℕ} (ha : Spec a) {v : ℕ} (hv : 0 < v)
    (homit : ∀ n, 0 < n → a n ≠ v) (B : ℕ) :
    ∃ n j r s x y : ℕ, ¬Diagonal a v n ∧ B < j ∧ j < r ∧ r < s ∧ s < n ∧
      n+j=r+s ∧ B<x ∧ B<y ∧ a r=v+x ∧ a s=v+y ∧ a j=v+x+y := by
  obtain ⟨N,hN⟩ := tail_shadow_of_omission ha hv homit B
  obtain ⟨n,hn,hfree⟩ := exists_late_diagonal_free ha v N
  obtain ⟨j,r,s,x,y,hj,hjr,hrs,hs,he,hx,hy,hrv,hsv,hjv⟩ := hN n hn
  have hne : r ≠ s := by
    rintro rfl
    exact hfree ⟨r,j,by omega,hjr,hs,he,by omega⟩
  exact ⟨n,j,r,s,x,y,hfree,hj,hjr,lt_of_le_of_ne hrs hne,hs,he,hx,hy,hrv,hsv,hjv⟩

end OMA.A285493

namespace OMA.A285493
open OMA.S_oeis_a285493

private def choices (n : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n + ((n - 1) / 2) * (n / 2))).filter (fun v => v ∉ bad n a)

private theorem choices_nonempty {n : ℕ} (hn : 0 < n) (a : ℕ → ℕ) :
    (choices n a).Nonempty := by
  by_contra h
  have hs : Finset.Icc 1 (n + ((n - 1) / 2) * (n / 2)) ⊆ bad n a := by
    intro v hv
    by_contra hbad
    exact h ⟨v, Finset.mem_filter.mpr ⟨hv, hbad⟩⟩
  have hh := Finset.card_le_card hs
  rw [Nat.card_Icc] at hh
  have hb := card_bad_le n a
  omega

/-- Least positive integer outside the forbidden set, searched within the proven bound. -/
def nextValue (n : ℕ) (a : ℕ → ℕ) : ℕ :=
  if hn : 0 < n then (choices n a).min' (choices_nonempty hn a) else 0

theorem nextValue_pos_not_mem {n : ℕ} (hn : 0 < n) (a : ℕ → ℕ) :
    0 < nextValue n a ∧ nextValue n a ∉ bad n a := by
  rw [nextValue, dif_pos hn]
  have hm := Finset.min'_mem _ (choices_nonempty hn a)
  obtain ⟨hi, hb⟩ := Finset.mem_filter.mp hm
  exact ⟨(Finset.mem_Icc.mp hi).1, hb⟩

theorem nextValue_le {n : ℕ} (hn : 0 < n) (a : ℕ → ℕ) {v : ℕ} (hv : 0 < v)
    (hb : v ∉ bad n a) : nextValue n a ≤ v := by
  rw [nextValue, dif_pos hn]
  by_cases h : v ≤ n + ((n - 1) / 2) * (n / 2)
  · exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv, h⟩, hb⟩)
  · have hm := Finset.min'_mem _ (choices_nonempty hn a)
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2.trans (by omega)

private theorem not_mem_bad_of_admissible {a : ℕ → ℕ} {n v : ℕ} (hv : 0 < v)
    (hfresh : ∀ m, 1 ≤ m → m < n → a m ≠ v)
    (hgood : Good (n - 1) a) (hupdate : Good n (Function.update a n v)) :
    v ∉ bad n a := by
  intro hm
  rw [bad, Finset.mem_union] at hm
  rcases hm with hm | hm
  · obtain ⟨i, hi, hiv⟩ := Finset.mem_image.mp hm
    exact hfresh (i + 1) (by omega) (by have := Finset.mem_range.mp hi; omega) hiv
  · obtain ⟨⟨e, d⟩, hp, hval⟩ := Finset.mem_image.mp hm
    obtain ⟨he, hd⟩ := Finset.mem_sigma.mp hp
    have he : e < (n - 1) / 2 := Finset.mem_range.mp he
    have hd : d < n - 2 * (e + 1) := Finset.mem_range.mp hd
    let j := n - (2 * (e + 1) + d)
    let r := n - (e + 1 + d)
    let s := n - (e + 1)
    change a r + a s - a j = v at hval
    apply (not_good_update_iff hgood).mpr _ hupdate
    refine ⟨j, r, s, ?_, ?_, ?_, ?_, ?_, by omega⟩ <;> dsimp [j, r, s] <;> omega

/-- The executable stored prefix, including a sentinel at index zero. -/
def history : ℕ → Array ℕ
  | 0 => #[0]
  | n + 1 =>
    let previous := history n
    previous.push (nextValue (n + 1) (fun k => previous[k]?.getD 0))

private theorem history_size (n : ℕ) : (history n).size = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history, Array.size_push, ih]

private theorem history_update (n : ℕ) :
    (fun k => (history (n + 1))[k]?.getD 0) =
      Function.update (fun k => (history n)[k]?.getD 0) (n + 1)
        (nextValue (n + 1) (fun k => (history n)[k]?.getD 0)) := by
  funext k
  rw [history, Array.getElem?_push, history_size]
  by_cases hk : k = n + 1
  · subst k
    simp
  · simp [hk]

private theorem good_history (n : ℕ) : Good n (fun k => (history n)[k]?.getD 0) := by
  induction n with
  | zero =>
    intro p q r s hp hpn
    omega
  | succ n ih =>
    rw [history_update]
    exact (admissible_of_not_mem_bad (by simpa using ih)
      (nextValue_pos_not_mem (Nat.succ_pos n) _).2).2

/-- The canonical greedy sequence, extended by zero at index zero. -/
def canonical (n : ℕ) : ℕ := (history n)[n]?.getD 0

theorem history_agrees {k n : ℕ} (hk : k ≤ n) : (history n)[k]?.getD 0 = canonical k := by
  induction n with
  | zero =>
    have h : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases h : k = n + 1
    · subst k
      rfl
    · have he := congrFun (history_update n) k
      rw [Function.update_of_ne h] at he
      exact he.trans (ih (by omega))

private theorem good_congr_prefix {a b : ℕ → ℕ} {n : ℕ}
    (h : ∀ k, 0 < k → k ≤ n → a k = b k) (ha : Good n a) : Good n b := by
  intro p q r s hp hpn hq hqn hr hrn hs hsn hi hv
  exact ha p q r s hp hpn hq hqn hr hrn hs hsn hi
    (by simpa only [h p hp hpn, h q hq hqn, h r hr hrn, h s hs hsn] using hv)

theorem canonical_spec : Spec canonical := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let a : ℕ → ℕ := fun k => (history m)[k]?.getD 0
  have he : canonical (m + 1) = nextValue (m + 1) a := by
    unfold canonical
    simpa [a] using congrFun (history_update m) (m + 1)
  have hp := nextValue_pos_not_mem (Nat.succ_pos m) a
  have ha : Good (m + 1 - 1) a := by simpa [a] using good_history m
  have hh := admissible_of_not_mem_bad ha hp.2
  refine ⟨he.symm ▸ hp.1, ?_, good_congr_prefix (fun _ _ hk => history_agrees hk)
    (good_history (m + 1)), ?_⟩
  · intro k hk hkm
    rw [he, ← history_agrees (show k ≤ m by omega)]
    exact hh.1 k hk hkm
  · intro v hv hfv hgv
    rw [he]
    apply nextValue_le (Nat.succ_pos m) a hv
    refine not_mem_bad_of_admissible hv ?_ ha ?_
    · intro k hk hkm
      simpa only [a, history_agrees (show k ≤ m by omega)] using hfv k hk hkm
    · apply good_congr_prefix _ hgv
      intro k _ hk
      by_cases h : k = m + 1
      · subst k
        simp
      · rw [Function.update_of_ne h, Function.update_of_ne h]
        exact (history_agrees (show k ≤ m by omega)).symm

/-- Every sequence satisfying the greedy specification agrees at every positive index. -/
theorem eq_canonical_of_spec {a : ℕ → ℕ} (ha : Spec a) {n : ℕ} (hn : 0 < n) :
    a n = canonical n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨has, haf, hag, ham⟩ := ha n hn
    obtain ⟨hcs, hcf, hcg, hcm⟩ := canonical_spec n hn
    have hupdate (x y : ℕ → ℕ) (hxy : ∀ k, 0 < k → k < n → x k = y k)
        (hg : Good n y) : Good n (Function.update x n (y n)) := by
      apply good_congr_prefix _ hg
      intro k hk hkn
      by_cases h : k = n
      · subst k
        simp
      · rw [Function.update_of_ne h, hxy k hk (by omega)]
    exact Nat.le_antisymm
      (ham _ hcs (fun k hk hkn => by rw [ih k hkn hk]; exact hcf k hk hkn)
        (hupdate a canonical (fun k hk hkn => ih k hkn hk) hcg))
      (hcm _ has (fun k hk hkn => by rw [← ih k hkn hk]; exact haf k hk hkn)
        (hupdate canonical a (fun k hk hkn => (ih k hkn hk).symm) hag))

end OMA.A285493


#print axioms OMA.A285493.diagonal_free_lower_bound
#print axioms OMA.A285493.unbounded_strict_obstructions
#print axioms OMA.A285493.canonical_spec
#print axioms OMA.A285493.eq_canonical_of_spec
