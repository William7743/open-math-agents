import OMAReductions.R_oeis_a306521_R1_H2_R1
-- Credit: @William7743

section
namespace Phase28
open Finset

theorem affine_step (x s t : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |(if Int.fract x < t then s else 0) -
      (t * ((⌊x+s⌋ : ℝ) - ⌊x⌋) + min (Int.fract (x+s)) t - min (Int.fract x) t)| ≤
    s * (((⌊x+s⌋ : ℝ) - ⌊x⌋) + ((⌊x+s-t⌋ : ℝ) - ⌊x-t⌋)) := by
  have hx := Int.fract_nonneg x
  have hx1 := Int.fract_lt_one x
  have hy := Int.fract_nonneg (x+s)
  have hy1 := Int.fract_lt_one (x+s)
  have he : Int.fract (x+s) = Int.fract x + s - ((⌊x+s⌋ : ℝ) - ⌊x⌋) := by
    simp only [Int.fract]; ring
  have hd : (⌊x-t⌋ : ℝ) ≤ ⌊x+s-t⌋ := by
    exact_mod_cast Int.floor_mono (show x-t ≤ x+s-t by linarith)
  have hf := Int.floor_mono (show x ≤ x+s by linarith)
  by_cases h : ⌊x+s⌋ = ⌊x⌋
  · rw [h, sub_self, mul_zero, zero_add, zero_add]
    rw [h, sub_self, sub_zero] at he
    have hp := mul_nonneg hs.le (sub_nonneg.mpr hd)
    by_cases ha : Int.fract x < t
    · rw [if_pos ha, min_eq_left ha.le]
      by_cases hb : Int.fract (x+s) ≤ t
      · rw [min_eq_left hb, he]; simp [hp]
      rw [min_eq_right (le_of_not_ge hb)]
      have h₁ : ⌊x-t⌋ < ⌊x⌋ := by
        apply Int.floor_lt.mpr
        unfold Int.fract at ha
        linarith
      have h₂ : ⌊x⌋ ≤ ⌊x+s-t⌋ := by
        apply Int.le_floor.mpr
        unfold Int.fract at ha he
        unfold Int.fract at hb
        rw [h] at hb
        linarith
      have h₃ : (1 : ℝ) ≤ (⌊x+s-t⌋ : ℝ) - ⌊x-t⌋ := by
        have : ⌊x-t⌋ + 1 ≤ ⌊x+s-t⌋ := by omega
        have h₄ : (⌊x-t⌋ : ℝ) + 1 ≤ ⌊x+s-t⌋ := by exact_mod_cast this
        linarith
      apply le_trans _ (show s ≤ _ from le_mul_of_one_le_right hs.le h₃)
      rw [abs_le]; constructor <;> linarith
    · rw [if_neg ha, min_eq_right (le_of_not_gt ha), min_eq_right (show t ≤ Int.fract (x+s) by linarith)]
      simpa using hp
  · have h₁ : ⌊x+s⌋ ≤ ⌊x⌋ + 1 := by
      have : (⌊x+s⌋ : ℝ) < (⌊x⌋ : ℝ) + 2 := by
        linarith [Int.floor_le (x+s), Int.lt_floor_add_one x]
      have h' : ⌊x+s⌋ < ⌊x⌋ + 2 := by exact_mod_cast this
      omega
    have h₂ : (⌊x+s⌋ : ℝ) - ⌊x⌋ = 1 := by
      rw [show ⌊x+s⌋ = ⌊x⌋ + 1 by omega]; push_cast; ring
    rw [h₂] at he ⊢
    apply le_trans _ (le_mul_of_one_le_right hs.le (show 1 ≤ 1 + ((⌊x+s-t⌋ : ℝ) - ⌊x-t⌋) by linarith))
    rw [mul_one, abs_le]
    split_ifs <;> simp only [min_def] <;> split_ifs <;> constructor <;> linarith


theorem affine_prefix (b s : ℝ) (H : ℕ) (t : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    |(((range H).filter (fun j : ℕ => Int.fract (b + s * j) < t)).card : ℝ) - H * t| ≤
      3 * (H * s + 1 / s + 2) := by
  let x : ℕ → ℝ := fun j => b + s * j
  let F : ℕ → ℝ := fun j => t * ⌊x j⌋ + min (Int.fract (x j)) t
  let G : ℕ → ℝ := fun j => s * ((⌊x j⌋ : ℝ) + ⌊x j - t⌋)
  let A : ℕ → ℝ := fun j => if Int.fract (x j) < t then s else 0
  have step (j : ℕ) : |A j - (F (j+1) - F j)| ≤ G (j+1) - G j := by
    have e : x (j+1) = x j + s := by simp [x]; ring
    dsimp only [A, F, G]
    rw [e]
    convert affine_step (x j) s t hs hs1 ht ht1 using 1 <;> ring_nf
  have hsum := (Finset.abs_sum_le_sum_abs (fun j => A j - (F (j+1) - F j)) (range H)).trans
    (Finset.sum_le_sum (fun j _ => step j))
  rw [sum_sub_distrib, sum_range_sub F, sum_range_sub G] at hsum
  have ha : ∑ j ∈ range H, A j = (((range H).filter (fun j : ℕ => Int.fract (b + s * j) < t)).card : ℝ) * s := by
    simp [A, x, ← Finset.sum_filter]
  rw [ha] at hsum
  have f (j : ℕ) : |F j - t * x j| ≤ 1 := by
    have hh := Int.fract_nonneg (x j)
    have hi := Int.fract_lt_one (x j)
    have hp := mul_nonneg ht hh
    have hq := mul_le_of_le_one_left hh ht1
    have hm := le_min hh ht
    have hn := min_le_left (Int.fract (x j)) t
    have he : F j - t * x j = min (Int.fract (x j)) t - t * Int.fract (x j) := by
      dsimp only [F]; unfold Int.fract; ring
    rw [he, abs_le]; constructor <;> linarith
  have g : G H - G 0 ≤ s * (2 * (H * s) + 2) := by
    dsimp only [G]
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hs.le
    have ex : x H - x 0 = H * s := by simp [x]; ring
    linarith [Int.floor_le (x H), Int.floor_le (x H-t), Int.lt_floor_add_one (x 0),
      Int.lt_floor_add_one (x 0-t)]
  have fe : |F H - F 0 - H * t * s| ≤ 2 := by
    have e : F H - F 0 - H * t * s = (F H - t * x H) - (F 0 - t * x 0) := by
      simp [x]; ring
    rw [e]; exact (abs_sub _ _).trans (by linarith [f H, f 0])
  apply le_of_mul_le_mul_right _ hs
  rw [show ∀ z : ℝ, |z| * s = |z * s| from fun z => by rw [abs_mul, abs_of_pos hs], sub_mul]
  have hh := hsum.trans g
  rw [abs_le] at hh fe ⊢
  have hs' : 1 / s * s = 1 := div_mul_cancel₀ _ hs.ne'
  have hp : 0 ≤ (H : ℝ) * s * s := by positivity
  constructor <;> nlinarith

theorem affine_window (b s : ℝ) (H : ℕ) (l u : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) :
    |(((Finset.range H).filter (fun j : ℕ => l ≤ Int.fract (b + s * j) ∧ Int.fract (b + s * j) < u)).card : ℝ) - H * (u - l)| ≤ 6 * (H * s + 1 / s + 2) := by
  have a := affine_prefix b s H l hs hs1 hl (hlu.trans hu)
  have c := affine_prefix b s H u hs hs1 (hl.trans hlu) hu
  let P : ℕ → ℝ := fun j => Int.fract (b + s * j)
  have e : ((range H).filter (fun j : ℕ => P j < u)) =
      ((range H).filter (fun j : ℕ => P j < l)) ∪ ((range H).filter (fun j : ℕ => l ≤ P j ∧ P j < u)) := by
    ext j
    simp only [mem_filter, mem_union]
    by_cases h : P j < l
    · simp [h, h.trans_le hlu]
    · simp [h, le_of_not_gt h]
  have d : Disjoint ((range H).filter (fun j : ℕ => P j < l)) ((range H).filter (fun j : ℕ => l ≤ P j ∧ P j < u)) := by
    exact disjoint_left.mpr fun j hj hk => (not_lt.mpr (mem_filter.mp hk).2.1) (mem_filter.mp hj).2
  have he := congrArg (fun z : Finset ℕ => (z.card : ℝ)) e
  rw [card_union_of_disjoint d, Nat.cast_add] at he
  dsimp only [P] at he
  rw [abs_le] at a c ⊢
  constructor <;> linarith

end Phase28
end

section
namespace Phase28
open Filter Topology

theorem cubic_blocks_density (P : ℕ → Prop) [DecidablePred P] (α : ℝ)
    (ha : 0 ≤ α) (hb : α ≤ 1)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
      |(((Finset.Ico (k^3) ((k+1)^3)).filter P).card : ℝ) -
        α * (((k:ℝ)+1)^3 - (k:ℝ)^3)| ≤ ε * (((k:ℝ)+1)^3 - (k:ℝ)^3)) :
    Tendsto (fun n : ℕ => (((Finset.range n).filter P).card : ℝ) / (n : ℝ))
      atTop (𝓝 α) := by
  let E := fun n : ℕ => (((Finset.range n).filter P).card : ℝ) - α * n
  have splitE (a b : ℕ) (hab : a ≤ b) :
      E b = E a + ((((Finset.Ico a b).filter P).card : ℝ) - α * ((b:ℝ) - a)) := by
    have hu : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
      ext i
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hd : Disjoint ((Finset.range a).filter P) ((Finset.Ico a b).filter P) := by
      simp only [Finset.disjoint_left, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      intros
      omega
    dsimp [E]
    rw [hu, Finset.filter_union, Finset.card_union_of_disjoint hd, Nat.cast_add]
    ring
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h (ε / 2) (by positivity))
  let C := |E (K^3)|
  have hC : 0 ≤ C := abs_nonneg _
  have acc (k : ℕ) (hk : K ≤ k) : |E (k^3)| ≤ C + ε / 2 * (k:ℝ)^3 := by
    induction k, hk using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ k hk ih =>
      rw [splitE (k^3) ((k+1)^3) (by gcongr; omega)]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith only [ih, hK k hk]
  obtain ⟨M, hM⟩ := exists_nat_gt ((C + 7) / (ε / 2))
  filter_upwards [eventually_ge_atTop ((K + M + 1)^3)] with n hn
  have hex : ∃ k : ℕ, n < (k+1)^3 :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by decide : 3 ≠ 0) _)⟩
  let k := Nat.find hex
  have hu : n < (k+1)^3 := Nat.find_spec hex
  have hl : k^3 ≤ n := by
    by_cases hz : k = 0
    · simp [hz]
    have hm : ¬ n < (k-1+1)^3 := Nat.find_min hex (show k-1 < k by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hm
    exact le_of_not_gt hm
  have hk : K + M + 1 ≤ k := by
    by_contra! hsmall
    have hp : (k+1)^3 ≤ (K+M+1)^3 := by gcongr; omega
    omega
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hkl : (k:ℝ)^3 ≤ n := by exact_mod_cast hl
  have hku : (n:ℝ) < ((k:ℝ)+1)^3 := by exact_mod_cast hu
  have hnp : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hkl
  have hbig : C + 7 < (k:ℝ) * (ε / 2) :=
    (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp
      (hM.trans_le (by exact_mod_cast (show M ≤ k by omega)))
  have hrem : C + ((n:ℝ) - (k:ℝ)^3) < ε / 2 * (k:ℝ)^3 := by
    have hs : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ hk1
    have ht : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith only [hk1]
    linarith only [hku, hs, ht, mul_le_mul_of_nonneg_left hs hC,
      mul_lt_mul_of_pos_right hbig (by positivity : 0 < (k:ℝ)^2)]
  have tail : |E n| ≤ |E (k^3)| + ((n:ℝ) - (k:ℝ)^3) := by
    rw [splitE _ _ hl]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    have hc := Finset.card_filter_le (Finset.Ico (k^3) n) P
    rw [Nat.card_Ico] at hc
    have hc' : (((Finset.Ico (k^3) n).filter P).card : ℝ) ≤ (n:ℝ) - (k:ℝ)^3 := by
      have ht := Nat.cast_le (α := ℝ) |>.2 hc
      rwa [Nat.cast_sub hl, Nat.cast_pow] at ht
    push_cast
    have hd := sub_nonneg.mpr hkl
    have hn0 : (0:ℝ) ≤ ((Finset.Ico (k^3) n).filter P).card := by positivity
    exact abs_le.mpr ⟨by linarith only [hn0, mul_le_mul_of_nonneg_right hb hd],
      by linarith only [hc', mul_nonneg ha hd]⟩
  rw [Real.dist_eq, div_sub' hnp.ne', mul_comm (n:ℝ) α, abs_div, abs_of_pos hnp, div_lt_iff₀ hnp]
  change |E n| < ε * (n:ℝ)
  linarith only [tail, acc k (by omega), hrem, mul_le_mul_of_nonneg_left hkl he.le]

end Phase28
end

section
open Filter Real
namespace Phase28

private lemma normalized {t L : ℝ} (ht : 0 ≤ t) (hL : 2 ≤ L) :
    |√((1+t)/(1+log (1+t)/L)) - (1 + (1-1/L)/2*t)| ≤ 2*t^2 := by
  have hl : 0 < L := by linarith
  have hp : 0 < 1+t := by linarith
  have hlog := log_le_sub_one_of_pos hp
  have hlow := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv, inv_eq_one_div, le_sub_iff_add_le, le_div_iff₀ hp] at hlow
  let u := log (1+t) / L
  have hu : 0 ≤ u := div_nonneg (log_nonneg (by linarith)) hl.le
  have hut : u ≤ t := by
    apply (div_le_iff₀ hl).2
    nlinarith
  have heu : 0 ≤ t/L-u := sub_nonneg.mpr (div_le_div_of_nonneg_right (by linarith) hl.le)
  have heu' : t/L-u ≤ t^2 := by
    unfold u
    rw [← sub_div, div_le_iff₀ hl]
    nlinarith [mul_le_mul_of_nonneg_left hlog ht, mul_le_mul_of_nonneg_left hL (sq_nonneg t)]
  let z := √((1+t)/(1+u))
  have hz : 0 ≤ z := sqrt_nonneg _
  have eq : z^2 * (1+u) = 1+t := by
    unfold z
    rw [sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  have hlo : 1 ≤ z := by
    by_contra! h
    have : z^2 < 1 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right this (show 0 < 1+u by positivity)]
  have hhi : z^2 ≤ 1+t := by nlinarith [mul_nonneg (sq_nonneg z) hu]
  have hd : (z-1)^2 ≤ t^2 := by
    have : z-1 ≤ t := by nlinarith
    exact pow_le_pow_left₀ (by linarith) this _
  have hm := mul_le_mul hut (show z^2-1 ≤ t by linarith) (by nlinarith) ht
  have hm' := mul_nonneg hu (show 0 ≤ z^2-1 by nlinarith)
  change |z - (1 + (1-1/L)/2*t)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [eq, heu, heu', hd, hm, hm', sq_nonneg (z-1), sq_nonneg t,
    show 1/L*t = t/L by ring]

private lemma slope_bounds {k δ : ℝ} (hk : 1 ≤ k) (hδ : 0 < δ)
    (hL : 2 ≤ log (k^3)) (hbig : 100 < δ*√k) (hbig' : 100 < δ^2*√k) :
    let b := √(k^3/log (k^3))
    let s := b * ((1-1/log (k^3))/2) / k^3
    0 < s ∧ s < δ ∧ 1 < δ*(k^2*s) ∧ b*(2*(7/k)^2) < δ := by
  have kp : 0 < k := by linarith
  let L := log (k^3)
  have hl : 0 < L := by change 2 ≤ L at hL; linarith
  let b := √(k^3/L)
  have bp : 0 < b := by unfold b; positivity
  have eb : b^2*L = k^3 := by
    unfold b
    rw [sq_sqrt (by positivity), div_mul_cancel₀ _ hl.ne']
  change 2 ≤ L at hL
  have hr := sq_sqrt kp.le
  have hroot : 0 < √k := by positivity
  have hlog : L ≤ 6*√k := by
    unfold L
    rw [log_pow]
    have hh := log_le_sub_one_of_pos hroot
    rw [log_sqrt kp.le] at hh
    norm_num
    linarith
  have ub : b ≤ k*√k := by
    have he : (k*√k)^2 = k^3 := by rw [mul_pow, hr]; ring
    nlinarith [mul_le_mul_of_nonneg_left hL (sq_nonneg b), mul_pos kp hroot]
  have lb : 4*k < δ*b := by
    have t : 16*L < δ^2*k := by
      nlinarith [mul_lt_mul_of_pos_right hbig' hroot,
        show δ^2 * √k * √k = δ^2*k by rw [mul_assoc, ← sq, hr]]
    have hh := mul_lt_mul_of_pos_right t (show 0 < k^2 by positivity)
    have hh' : (4*k)^2 * L < (δ*b)^2 * L := by
      rw [mul_pow δ, mul_assoc, eb]
      linarith
    have := lt_of_mul_lt_mul_right hh' hl.le
    nlinarith [mul_pos hδ bp]
  let c := (1-1/L)/2
  have hc : 1/4 ≤ c := by
    have : 1/L ≤ 1/2 := (div_le_iff₀ hl).2 (by linarith)
    unfold c
    linarith
  have hc' : c ≤ 1 := by unfold c; linarith [one_div_pos.mpr hl]
  have small : 98*b < δ*k^2 := by
    have hh := mul_lt_mul_of_pos_right hbig (mul_pos kp hroot)
    have he : δ*√k*(k*√k) = δ*k^2 := by
      calc
        _ = δ*k*(√k)^2 := by ring
        _ = _ := by rw [hr]; ring
    rw [he] at hh
    linarith
  change 0 < b*c/k^3 ∧ b*c/k^3 < δ ∧ 1 < δ*(k^2*(b*c/k^3)) ∧ b*(2*(7/k)^2) < δ
  refine ⟨by have : 0 < c := by linarith
             positivity, (div_lt_iff₀ (by positivity : 0 < k^3)).2 ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hc' bp.le,
      mul_le_mul_of_nonneg_left hk (show 0 ≤ δ*k^2 by positivity)]
  · rw [show δ*(k^2*(b*c/k^3)) = δ*b*c/k by field_simp]
    apply (lt_div_iff₀ kp).2
    nlinarith [mul_le_mul_of_nonneg_left hc (mul_pos hδ bp).le]
  · rw [show b*(2*(7/k)^2) = 98*b/k^2 by ring]
    exact (div_lt_iff₀ (by positivity : 0 < k^2)).2 small

private lemma interval {k x : ℝ} (hk : 1 ≤ k) (hx : k^3 ≤ x) (hx' : x < (k+1)^3)
    (hL : 2 ≤ log (k^3)) :
    let b := √(k^3/log (k^3))
    let s := b*((1-1/log (k^3))/2)/k^3
    |√(x/log x) - (b+s*(x-k^3))| ≤ b*(2*(7/k)^2) := by
  have kp : 0 < k := by linarith
  have ka : 0 < k^3 := by positivity
  have xp : 0 < x := ka.trans_le hx
  let L := log (k^3)
  change 2 ≤ L at hL
  have lp : 0 < L := by linarith
  let t := (x-k^3)/k^3
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) ka.le
  have ht' : t ≤ 7/k := by
    apply (div_le_iff₀ ka).2
    rw [show 7/k*k^3 = 7*k^2 by field_simp]
    nlinarith
  have et : 1+t = x/k^3 := by unfold t; field_simp; ring
  have el : 1+log (1+t)/L = log x/L := by
    rw [et, log_div xp.ne' ka.ne']
    change 1+(log x-L)/L = _
    field_simp
    ring
  let b := √(k^3/L)
  have bp : 0 < b := by unfold b; positivity
  have hxl : 0 < log x := by linarith [log_le_log ka hx, show log (k^3) = L from rfl]
  have ex : √(x/log x) = b*√((1+t)/(1+log (1+t)/L)) := by
    unfold b
    rw [← sqrt_mul (by positivity), el, et]
    congr 1
    field_simp
  change |√(x/log x) - (b+b*((1-1/L)/2)/k^3*(x-k^3))| ≤ _
  rw [ex, show b+b*((1-1/L)/2)/k^3*(x-k^3) = b*(1+(1-1/L)/2*t) by unfold t; ring,
    ← mul_sub, abs_mul, abs_of_pos bp]
  exact mul_le_mul_of_nonneg_left ((normalized ht hL).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht ht' 2) (by norm_num))) bp.le

theorem cubic_approx : ∀ δ:ℝ, 0<δ → ∀ᶠ k:ℕ in Filter.atTop, ∃ b s:ℝ,
    0<s ∧ s<δ ∧ 1<δ*((k:ℝ)^2*s) ∧ ∀ x:ℕ, k^3 ≤ x → x < (k+1)^3 →
    |Real.sqrt ((x:ℝ)/Real.log (x:ℝ)) - (b+s*((x:ℝ)-(k:ℝ)^3))| < δ := by
  intro δ hδ
  have hcast : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := tendsto_sqrt_atTop.comp hcast
  filter_upwards [hcast.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp hcast).eventually (eventually_ge_atTop 2),
    hs.eventually (eventually_gt_atTop (100/δ)),
    hs.eventually (eventually_gt_atTop (100/δ^2))] with k hk hl h1 h2
  change 2 ≤ log (k:ℝ) at hl
  have hL : 2 ≤ log ((k:ℝ)^3) := by rw [log_pow]; norm_num; linarith
  obtain ⟨hp,hu,hw,he⟩ := slope_bounds hk hδ hL
    ((div_lt_iff₀' hδ).mp h1) ((div_lt_iff₀' (by positivity : 0 < δ^2)).mp h2)
  refine ⟨√((k:ℝ)^3/log ((k:ℝ)^3)), _, hp, hu, hw, ?_⟩
  intro x hx hx'
  exact lt_of_le_of_lt (interval (x := (x:ℝ)) hk (by exact_mod_cast hx)
    (by exact_mod_cast hx') hL) he

end Phase28
end

section
open Filter Finset
namespace Phase28

private theorem window_shift {x y l u d : ℝ} (h : |x - y| < d)
    (hl : 0 ≤ l - d) (hu : u + d ≤ 1)
    (hx : l ≤ Int.fract x ∧ Int.fract x < u) :
    l - d ≤ Int.fract y ∧ Int.fract y < u + d := by
  rw [Int.fract] at hx
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  have a : l - d ≤ y - (⌊x⌋ : ℝ) := by linarith
  have b : y - (⌊x⌋ : ℝ) < u + d := by linarith
  rw [← Int.fract_sub_intCast y ⌊x⌋, Int.fract_eq_self.mpr ⟨hl.trans a, b.trans_le hu⟩]
  exact ⟨a,b⟩

private theorem window_translate (A H : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Ico A (A+H)).filter P).card =
    ((range H).filter fun j => P (A+j)).card := by
  symm
  apply card_bij (fun j _ => A+j)
  · intro j hj
    simp only [mem_filter, mem_range, mem_Ico] at *
    exact ⟨⟨by omega, by omega⟩, hj.2⟩
  · intro i _ j _ h
    exact Nat.add_left_cancel h
  · intro x hx
    simp only [mem_filter, mem_range, mem_Ico] at *
    refine ⟨x-A, ⟨by omega, ?_⟩, by omega⟩
    rw [Nat.add_sub_of_le hx.1.1]
    exact hx.2

set_option maxHeartbeats 800000 in
theorem patch_window (f : ℕ → ℝ)
    (haff : ∀ (b s : ℝ) (H : ℕ) (l u : ℝ), 0 < s → s ≤ 1 → 0 ≤ l → l ≤ u → u ≤ 1 →
      |(((Finset.range H).filter (fun j : ℕ => l ≤ Int.fract (b + s * j) ∧ Int.fract (b + s * j) < u)).card : ℝ) - H * (u - l)| ≤ 6 * (H * s + 1 / s + 2))
    (happ : ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∃ b s : ℝ,
      0 < s ∧ s < δ ∧ 1 < δ * ((k:ℝ)^2*s) ∧
      ∀ x : ℕ, k^3 ≤ x → x < (k+1)^3 → |f x - (b+s*((x:ℝ)-(k:ℝ)^3))| < δ)
    (l u : ℝ) (hl : 0 < l) (hlu : l < u) (hu : u < 1) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    |(((Finset.Ico (k^3) ((k+1)^3)).filter (fun x => l ≤ Int.fract (f x) ∧ Int.fract (f x) < u)).card : ℝ) -
      (u-l) * (((k:ℝ)+1)^3 - (k:ℝ)^3)| ≤ ε * (((k:ℝ)+1)^3 - (k:ℝ)^3) := by
  intro ε hε
  obtain ⟨d, hd, hdm⟩ := exists_between (show (0:ℝ) < min (min l (1-u)) (min ((u-l)/2) (ε/26)) from
    lt_min (lt_min hl (by linarith)) (lt_min (by linarith) (by linarith)))
  simp only [lt_min_iff] at hdm
  filter_upwards [happ d hd] with k hk
  obtain ⟨b,s,hs,hsd,hks,hf⟩ := hk
  let H := (k+1)^3 - k^3
  have hk3 : k^3 ≤ (k+1)^3 := Nat.pow_le_pow_left (by omega) _
  have hH : (H:ℝ) = ((k:ℝ)+1)^3 - (k:ℝ)^3 := by
    unfold H
    rw [Nat.cast_sub hk3]
    push_cast; rfl
  have hHk : (k:ℝ)^2 ≤ H := by rw [hH]; nlinarith [sq_nonneg (k:ℝ), Nat.cast_nonneg (α := ℝ) k]
  have hs1 : s ≤ 1 := by linarith
  have hi : 1 / s ≤ d * H := by
    apply (div_le_iff₀ hs).mpr
    nlinarith only [hks, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHk hs.le) hd.le]
  have hone : 1 ≤ 1 / s := (le_div_iff₀ hs).mpr (by linarith)
  have herr : 6 * (H * s + 1 / s + 2) + 2*d*H ≤ ε*H := by
    have hnn : 0 ≤ (H:ℝ) := by positivity
    nlinarith only [hi, hone, mul_le_mul_of_nonneg_right hsd.le hnn,
      mul_le_mul_of_nonneg_right (show 26*d ≤ ε by linarith) hnn]
  have hclose (j : ℕ) (hj : j < H) : |f (k^3+j) - (b+s*j)| < d := by
    have hh := hf (k^3+j) (by omega) (by unfold H at hj; omega)
    push_cast at hh
    simpa only [add_sub_cancel_left] using hh
  have low := (abs_le.mp (haff b s H (l+d) (u-d) hs hs1 (by linarith) (by linarith) (by linarith))).1
  have high := (abs_le.mp (haff b s H (l-d) (u+d) hs hs1 (by linarith) (by linarith) (by linarith))).2
  rw [← hH, show (k+1)^3 = k^3 + H from (Nat.add_sub_of_le hk3).symm, window_translate]
  apply abs_le.mpr
  constructor
  · have hc : ((range H).filter (fun j : ℕ => l+d ≤ Int.fract (b+s*j) ∧ Int.fract (b+s*j) < u-d)).card ≤
        ((range H).filter (fun j : ℕ => l ≤ Int.fract (f (k^3+j)) ∧ Int.fract (f (k^3+j)) < u)).card := by
      apply card_le_card
      intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      have h := hclose j (mem_range.mp hj)
      rw [abs_sub_comm] at h
      have hw := window_shift h (l := l+d) (u := u-d) (by linarith) (by linarith) hp
      exact mem_filter.mpr ⟨hj, by simpa using hw⟩
    linarith only [low, herr, Nat.cast_le (α := ℝ) |>.mpr hc]
  · have hc : ((range H).filter (fun j : ℕ => l ≤ Int.fract (f (k^3+j)) ∧ Int.fract (f (k^3+j)) < u)).card ≤
        ((range H).filter (fun j : ℕ => l-d ≤ Int.fract (b+s*j) ∧ Int.fract (b+s*j) < u+d)).card := by
      apply card_le_card
      intro j hj
      obtain ⟨hj,hp⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hj, window_shift (hclose j (mem_range.mp hj)) (l := l) (u := u)
        (by linarith) (by linarith) hp⟩
    linarith only [high, herr, Nat.cast_le (α := ℝ) |>.mpr hc]

end Phase28
end

section
namespace Phase28

theorem icc_quarter (W : ℕ → Prop) [DecidablePred W]
    (h : Filter.Tendsto (fun n : ℕ => (((Finset.range n).filter W).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds (1/4 : ℝ))) :
    ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((q : ℤ)+1)*|4*(((Finset.Icc 2 n).filter W).card : ℤ)-(n : ℤ)| < 4*(n : ℤ) := by
  intro q
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1
    ((Metric.tendsto_nhds.1 h) (1 / (2 * ((q : ℝ)+1))) (by positivity))
  refine ⟨max K (4*(q+1)), fun n hn => ?_⟩
  have hn' : 4*((q : ℝ)+1) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right K (4*(q+1))).trans hn
  have hnpos : (0 : ℝ) < n := by linarith
  let A := (Finset.range n).filter W
  let B := (Finset.Icc 2 n).filter W
  have hA : A.card ≤ B.card + 2 := by
    have hs : A ⊆ B ∪ Finset.range 2 := by
      intro t ht
      simp only [A, B, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc] at *
      exact if h2 : t < 2 then Or.inr h2 else Or.inl ⟨⟨by omega,ht.1.le⟩,ht.2⟩
    exact (Finset.card_le_card hs).trans (by simpa using Finset.card_union_le B (Finset.range 2))
  have hB : B.card ≤ A.card + 1 := by
    have hs : B ⊆ A ∪ {n} := by
      intro t ht
      simp only [A, B, Finset.mem_filter, Finset.mem_range, Finset.mem_union,
        Finset.mem_Icc, Finset.mem_singleton] at ht ⊢
      exact if he : t = n then Or.inr he else Or.inl ⟨by omega,ht.2⟩
    exact (Finset.card_le_card hs).trans (by simpa using Finset.card_union_le A {n})
  have h₁ : (A.card : ℝ) ≤ B.card + 2 := by exact_mod_cast hA
  have h₂ : (B.card : ℝ) ≤ A.card + 1 := by exact_mod_cast hB
  have hq : 0 < (q : ℝ)+1 := by positivity
  have hm := hK n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq, abs_lt] at hm
  change -(1 / (2 * ((q : ℝ)+1))) < (A.card : ℝ) / n - 1/4 ∧
    (A.card : ℝ) / n - 1/4 < 1 / (2 * ((q : ℝ)+1)) at hm
  obtain ⟨hl,hu⟩ := hm
  field_simp at hl hu
  have goal : ((q : ℝ)+1)*|4*(B.card : ℝ)-(n : ℝ)| < 4*(n : ℝ) := by
    rw [← abs_of_pos hq, ← abs_mul, abs_lt]
    constructor
    · linarith [mul_le_mul_of_nonneg_left h₁ hq.le]
    · linarith [mul_le_mul_of_nonneg_left h₂ hq.le]
  change ((q : ℤ)+1)*|4*(B.card : ℤ)-(n : ℤ)| < 4*(n : ℤ)
  exact_mod_cast goal

end Phase28
end

section
namespace Phase28

theorem density_phase (l u : ℝ) (hl : 0 < l) (hlu : l < u) (hu : u < 1) :
    Filter.Tendsto (fun n : ℕ =>
      (((Finset.range n).filter (fun m : ℕ => l ≤ Int.fract (Real.sqrt ((m:ℝ)/Real.log m)) ∧
        Int.fract (Real.sqrt ((m:ℝ)/Real.log m)) < u)).card : ℝ) / n) Filter.atTop (nhds (u-l)) :=
  cubic_blocks_density _ _ (by linarith) (by linarith)
    (patch_window _ affine_window cubic_approx l u hl hlu hu)

theorem quarter_phase :
    let W := fun m : ℕ => Int.fract (Real.sqrt ((m:ℝ)/Real.log m)) ∈ Set.Ico (1/2 : ℝ) (3/4)
    ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((q:ℤ)+1) *
      |4 * (((Finset.Icc 2 n).filter W).card : ℤ) - n| < 4 * (n:ℤ) := by
  apply icc_quarter
  have h := density_phase (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num)
  rw [show (3/4 : ℝ) - 1/2 = 1/4 by norm_num] at h
  exact h

end Phase28
end

theorem OMA.solution : OMA.R_oeis_a306521_R1_H2_R1.H1 := Phase28.quarter_phase
