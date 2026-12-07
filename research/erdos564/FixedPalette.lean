import Mathlib

/-!
# Fixed three-colour compressions of the four-colour stepping-up construction

A graph on d splitting levels and a fixed table give a colouring of triples in
the binary cube. The table takes the orientation of the consecutive largest
differing bits and the graph edge colour on those bits. For maps into three
colours we prove an explicit upper bound on the dimension needed to force
a clique. If neither edge colour collapses its two orientations, the exact
largest clique has d+1 vertices. For the column merge used by Conlon, Fox and
Sudakov we characterize its cliques by two graph clique numbers.

The graph and orientation convention is the four-colour construction of
Erdős and Hajnal. The column merge is from Conlon, Fox and Sudakov,
*Hypergraph Ramsey numbers*, Theorem 4.1 (https://arxiv.org/abs/0808.3760).
The results here concern fixed tables on those four labels; the unrestricted
three-colour Ramsey lower bound is a separate question.

Main theorems in namespace RamseyTree:
* Tree.realize and Tree.of_cube give the two directions of the tree encoding.
* compressed_clique and dyadic_cutoff bound all three-colour tables.
* oriented_exact and column_exact give the two exact clique calculations.
-/

namespace RamseyTree

inductive Tree where
  | leaf
  | fork (r : ℕ) (l t : Tree)

def Tree.levels : Tree → Finset ℕ
  | .leaf => ∅
  | .fork r l t => insert r (l.levels ∪ t.levels)

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .fork _ l t => l.leaves + t.leaves

def Tree.good (A B : ℕ → ℕ → Prop) : Tree → Prop
  | .leaf => True
  | .fork r l t =>
    Tree.good A B l ∧ Tree.good A B t ∧
      (∀ x ∈ l.levels, x < r ∧ A x r) ∧ (∀ x ∈ t.levels, x < r ∧ B x r)

theorem exists_tree (A B : ℕ → ℕ → Prop) (S : Finset ℕ)
    (hS : ∀ x ∈ S, ∀ r ∈ S, x < r → A x r ∨ B x r) :
    ∃ t : Tree, t.levels = S ∧ t.leaves = S.card + 1 ∧ Tree.good A B t := by
  classical
  revert hS
  refine Finset.strongInductionOn S ?_
  intro S ih hS
  by_cases hne : S.Nonempty
  · let r := S.max' hne
    have hr : r ∈ S := Finset.max'_mem S hne
    let U := S.erase r
    let L := U.filter (fun x => A x r)
    let R := U.filter (fun x => ¬ A x r)
    have hLS : L ⊆ U := Finset.filter_subset _ _
    have hRS : R ⊆ U := Finset.filter_subset _ _
    have hUS : U ⊆ S := Finset.erase_subset _ _
    have hProper (V : Finset ℕ) (hV : V ⊆ U) : V ⊂ S := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hV.trans hUS, ?_⟩
      intro heq
      exact (Finset.mem_erase.mp (hV (heq.symm ▸ hr))).1 rfl
    have hInherit (V : Finset ℕ) (hV : V ⊆ U) :
        ∀ x ∈ V, ∀ y ∈ V, x < y → A x y ∨ B x y :=
      fun x hx y hy hxy => hS x (hUS (hV hx)) y (hUS (hV hy)) hxy
    obtain ⟨l, hl, hlcard, hlgood⟩ := ih L (hProper L hLS) (hInherit L hLS)
    obtain ⟨t, ht, htcard, htgood⟩ := ih R (hProper R hRS) (hInherit R hRS)
    have hUnion : L ∪ R = U := by
      ext x
      simp [L, R]
      tauto
    have hDisj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro x hx hy
      exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
    have hCard : L.card + R.card = U.card := by
      rw [← hUnion, Finset.card_union_of_disjoint hDisj]
    have hEraseCard : U.card = S.card - 1 := Finset.card_erase_of_mem hr
    have hPos : 0 < S.card := Finset.card_pos.mpr hne
    have hlt (x : ℕ) (hx : x ∈ U) : x < r := by
      obtain ⟨hxr, hxS⟩ := Finset.mem_erase.mp hx
      exact lt_of_le_of_ne (Finset.le_max' S x hxS) hxr
    refine ⟨.fork r l t, ?_, ?_, hlgood, htgood, ?_, ?_⟩
    · change insert r (l.levels ∪ t.levels) = S
      rw [hl, ht, hUnion, Finset.insert_erase hr]
    · change l.leaves + t.leaves = S.card + 1
      omega
    · intro x hx
      rw [hl] at hx
      exact ⟨hlt x (hLS hx), (Finset.mem_filter.mp hx).2⟩
    · intro x hx
      rw [ht] at hx
      have hxU := hRS hx
      have hxr := hlt x hxU
      exact ⟨hxr, (hS x (hUS hxU) r hr hxr).resolve_left (Finset.mem_filter.mp hx).2⟩
  · have hEmpty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst S
    exact ⟨.leaf, rfl, rfl, trivial⟩

end RamseyTree

namespace RamseyTree

def delta (x y : ℕ) : ℕ := Nat.log2 (x ^^^ y)

private theorem delta_xor_nonzero {x y : ℕ} (h : x ≠ y) : (x ^^^ y) ≠ 0 := by
  intro he
  have hh : (x ^^^ y) ^^^ y = 0 ^^^ y := congrArg (· ^^^ y) he
  simp at hh
  exact h hh

private theorem delta_cross {x y r : ℕ} (hx : x < 2^r) (hy : y < 2^r) :
    delta x (2^r + y) = r := by
  have hb : 2^r + y < 2^(r+1) := by
    rw [pow_succ]
    omega
  have hq : (2^r + y) / 2^r = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hy]
  have hdiv : (x ^^^ (2^r + y)) / 2^r = 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_eq_of_lt hx, hq, Nat.zero_xor]
  have hne : (x ^^^ (2^r + y)) ≠ 0 := delta_xor_nonzero (by omega)
  apply Nat.le_antisymm
  · exact Nat.lt_succ_iff.mp ((Nat.log2_lt hne).2
      (Nat.xor_lt_two_pow (by omega) hb))
  · apply (Nat.le_log2 hne).2
    have hh := Nat.mod_add_div (x ^^^ (2^r + y)) (2^r)
    rw [hdiv, Nat.mul_one] at hh
    omega

private theorem delta_shift {x y r : ℕ} (hx : x < 2^r) (hy : y < 2^r) :
    delta (2^r + x) (2^r + y) = delta x y := by
  have div_one (a : ℕ) (ha : a < 2^r) : (2^r + a) / 2^r = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt ha]
  have mod_low (a : ℕ) (ha : a < 2^r) : (2^r + a) % 2^r = a := by
    simp [Nat.mod_eq_of_lt ha]
  have hdiv : ((2^r + x) ^^^ (2^r + y)) / 2^r = 0 := by
    rw [Nat.xor_div_two_pow, div_one x hx, div_one y hy, Nat.xor_self]
  have hmod : ((2^r + x) ^^^ (2^r + y)) % 2^r = x ^^^ y := by
    rw [Nat.xor_mod_two_pow, mod_low x hx, mod_low y hy]
  have hh := Nat.mod_add_div ((2^r + x) ^^^ (2^r + y)) (2^r)
  rw [hmod, hdiv, Nat.mul_zero, Nat.add_zero] at hh
  simp [delta, ← hh]

theorem delta_lt {x y d : ℕ} (hx : x < 2^d) (hy : y < 2^d) (hxy : x < y) :
    delta x y < d :=
  (Nat.log2_lt (delta_xor_nonzero (ne_of_lt hxy))).2 (Nat.xor_lt_two_pow hx hy)

private theorem bits_at_delta {x y : ℕ} (hxy : x < y) :
    (x / 2^(delta x y)) % 2 = 0 ∧ (y / 2^(delta x y)) % 2 = 1 := by
  let r := delta x y
  have hlow : 2^r ≤ x ^^^ y := Nat.log2_self_le (delta_xor_nonzero (ne_of_lt hxy))
  have hupp : x ^^^ y < 2^(r+1) := Nat.lt_log2_self
  have hpos : 0 < 2^r := by positivity
  have hone : (x ^^^ y) / 2^r = 1 := by
    apply Nat.le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul hpos).2
      simpa [pow_succ, Nat.mul_comm] using hupp
    · exact (Nat.le_div_iff_mul_le hpos).2 (by simpa using hlow)
  rw [Nat.xor_div_two_pow] at hone
  have hqle : x / 2^r ≤ y / 2^r := Nat.div_le_div_right hxy.le
  have hqeq := congrArg (· / 2) hone
  rw [Nat.xor_div_two] at hqeq
  have hhalf : (x / 2^r) / 2 = (y / 2^r) / 2 := by
    by_contra hn
    exact delta_xor_nonzero hn (by simpa using hqeq)
  have hpar : ¬ ((x / 2^r) % 2 = 1 ↔ (y / 2^r) % 2 = 1) :=
    Nat.xor_mod_two_eq_one.mp (by simp [hone])
  change (x / 2^r) % 2 = 0 ∧ (y / 2^r) % 2 = 1
  omega

theorem delta_adjacent_ne {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    delta x y ≠ delta y z := by
  intro he
  have hl := (bits_at_delta hxy).2
  have hr := (bits_at_delta hyz).1
  rw [he, hr] at hl
  omega

theorem Tree.realize {A B : ℕ → ℕ → Prop} {t : Tree} (hg : t.good A B)
    {d : ℕ} (hd : ∀ r ∈ t.levels, r < d) :
    ∃ S : Finset ℕ, (∀ x ∈ S, x < 2^d) ∧ S.card = t.leaves ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → delta x y ∈ t.levels) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z →
        if delta x y < delta y z then A (delta x y) (delta y z)
        else B (delta y z) (delta x y)) := by
  induction t generalizing d with
  | leaf =>
    refine ⟨{0}, ?_, by simp [Tree.leaves], ?_, ?_⟩
    · simp
    · simp
    · simp
  | fork r l t ihl iht =>
    obtain ⟨hgl, hgt, hleft, hright⟩ := hg
    obtain ⟨L, hL, cL, pL, trL⟩ := ihl hgl (fun a ha => (hleft a ha).1)
    obtain ⟨R, hR, cR, pR, trR⟩ := iht hgt (fun a ha => (hright a ha).1)
    let up : ℕ ↪ ℕ := ⟨fun a => 2^r + a, fun _ _ h => Nat.add_left_cancel h⟩
    have mem_side (a : ℕ) :
        a ∈ L ∪ R.map up ↔ a ∈ L ∨ ∃ b ∈ R, 2^r + b = a := by
      rw [Finset.mem_union, Finset.mem_map]
      rfl
    have hd' : r < d := hd r (by simp [Tree.levels])
    have hpow : 2^(r+1) ≤ 2^d := Nat.pow_le_pow_right (by decide) hd'
    have hdisj : Disjoint L (R.map up) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨b, hb, he⟩ := Finset.mem_map.mp hb
      change 2^r + b = a at he
      have := hL a ha
      omega
    refine ⟨L ∪ R.map up, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases (mem_side a).1 ha with ha | ⟨b, hb, rfl⟩
      · have := hL a ha
        rw [pow_succ] at hpow
        omega
      · have := hR b hb
        rw [pow_succ] at hpow
        omega
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, cL, cR, Tree.leaves]
    · intro x hxS y hyS hxy
      rcases (mem_side x).1 hxS with hx | ⟨x, hx, rfl⟩ <;>
        rcases (mem_side y).1 hyS with hy | ⟨y, hy, rfl⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (pL x hx y hy hxy))
      · rw [delta_cross (hL x hx) (hR y hy)]
        simp [Tree.levels]
      · have := hL y hy
        omega
      · rw [delta_shift (hR x hx) (hR y hy)]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (pR x hx y hy (by omega)))
    · intro x hxS y hyS z hzS hxy hyz
      rcases (mem_side x).1 hxS with hx | ⟨x, hx, rfl⟩ <;>
        rcases (mem_side y).1 hyS with hy | ⟨y, hy, rfl⟩ <;>
        rcases (mem_side z).1 hzS with hz | ⟨z, hz, rfl⟩
      · exact trL x hx y hy z hz hxy hyz
      · have h := hleft _ (pL x hx y hy hxy)
        rw [delta_cross (hL y hy) (hR z hz), if_pos h.1]
        exact h.2
      · have := hL z hz
        omega
      · have h := hright _ (pR y hy z hz (by omega))
        rw [delta_cross (hL x hx) (hR y hy), delta_shift (hR y hy) (hR z hz),
          if_neg (by omega : ¬r < delta y z)]
        exact h.2
      · have := hL y hy
        omega
      · have := hL y hy
        omega
      · have := hL z hz
        omega
      · rw [delta_shift (hR x hx) (hR y hy), delta_shift (hR y hy) (hR z hz)]
        exact trR x hx y hy z hz (by omega) (by omega)

end RamseyTree

namespace RamseyTree

theorem Tree.of_cube {A B : ℕ → ℕ → Prop} {S : Finset ℕ} {d : ℕ}
    (hs : S.Nonempty) (hd : ∀ x ∈ S, x < 2^d)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z →
      if delta x y < delta y z then A (delta x y) (delta y z)
      else B (delta y z) (delta x y)) :
    ∃ t : Tree, t.good A B ∧ t.leaves = S.card ∧
      (∀ a, a ∈ t.levels ↔ ∃ x ∈ S, ∃ y ∈ S, x < y ∧ delta x y = a) := by
  induction d generalizing S with
  | zero =>
    obtain ⟨a, ha⟩ := hs
    have ha0 : a = 0 := by simpa using (hd a ha)
    subst a
    have hS : S = {0} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx => by simpa using (hd x hx), fun hx => hx ▸ ha⟩
    subst S
    exact ⟨.leaf, trivial, by simp [Tree.leaves], by simp [Tree.levels]⟩
  | succ d ih =>
    let L := S.filter (· < 2^d)
    let R := (Finset.range (2^d)).filter (fun x => 2^d + x ∈ S)
    let up : ℕ ↪ ℕ := ⟨fun x => 2^d + x, fun _ _ h => Nat.add_left_cancel h⟩
    have hL (x : ℕ) : x ∈ L ↔ x ∈ S ∧ x < 2^d := Finset.mem_filter
    have hR (x : ℕ) : x ∈ R ↔ x < 2^d ∧ 2^d + x ∈ S := by
      simp [R]
    have hpart (x : ℕ) : x ∈ S ↔ x ∈ L ∨ ∃ y ∈ R, 2^d + y = x := by
      constructor
      · intro hx
        by_cases hlt : x < 2^d
        · exact Or.inl ((hL x).2 ⟨hx, hlt⟩)
        · have hb := hd x hx
          rw [pow_succ] at hb
          have he : 2^d + (x - 2^d) = x := by omega
          exact Or.inr ⟨x - 2^d, (hR _).2 ⟨by omega, by rwa [he]⟩, he⟩
      · rintro (hx | ⟨y, hy, rfl⟩)
        · exact ((hL x).1 hx).1
        · exact ((hR y).1 hy).2
    have hdecomp : S = L ∪ R.map up := by
      ext x
      rw [Finset.mem_union, Finset.mem_map, hpart]
      rfl
    have hdisj : Disjoint L (R.map up) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, _, he⟩ := Finset.mem_map.mp hx'
      change 2^d + y = x at he
      have := ((hL x).1 hx).2
      omega
    have hcard : S.card = L.card + R.card := by
      rw [hdecomp, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    have hl (x : ℕ) (hx : x ∈ L) : x < 2^d := ((hL x).1 hx).2
    have hr (x : ℕ) (hx : x ∈ R) : x < 2^d := ((hR x).1 hx).1
    have sl (x : ℕ) (hx : x ∈ L) : x ∈ S := ((hL x).1 hx).1
    have sr (x : ℕ) (hx : x ∈ R) : 2^d + x ∈ S := ((hR x).1 hx).2
    have tl : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, x < y → y < z →
        if delta x y < delta y z then A (delta x y) (delta y z)
        else B (delta y z) (delta x y) := by
      intro x hx y hy z hz hxy hyz
      exact ht x (sl _ hx) y (sl _ hy) z (sl _ hz) hxy hyz
    have tr : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x < y → y < z →
        if delta x y < delta y z then A (delta x y) (delta y z)
        else B (delta y z) (delta x y) := by
      intro x hx y hy z hz hxy hyz
      simpa only [delta_shift (hr x hx) (hr y hy), delta_shift (hr y hy) (hr z hz)]
        using ht _ (sr _ hx) _ (sr _ hy) _ (sr _ hz) (by omega) (by omega)
    by_cases hLn : L.Nonempty
    · obtain ⟨l, gl, cl, dl⟩ := ih hLn hl tl
      by_cases hRn : R.Nonempty
      · obtain ⟨r, gr, cr, dr⟩ := ih hRn hr tr
        obtain ⟨left, hleft⟩ := hLn
        obtain ⟨right, hright⟩ := hRn
        refine ⟨.fork d l r, ⟨gl, gr, ?_, ?_⟩, ?_, ?_⟩
        · intro a ha
          obtain ⟨x, hx, y, hy, hxy, hae⟩ := (dl a).1 ha
          have hlt := delta_lt (hl _ hx) (hl _ hy) hxy
          have hT := ht x (sl _ hx) y (sl _ hy) _ (sr _ hright) hxy (by have := hl _ hy; omega)
          rw [delta_cross (hl _ hy) (hr _ hright), if_pos hlt, hae] at hT
          exact ⟨hae ▸ hlt, hT⟩
        · intro a ha
          obtain ⟨x, hx, y, hy, hxy, hae⟩ := (dr a).1 ha
          have hlt := delta_lt (hr _ hx) (hr _ hy) hxy
          have hT := ht left (sl _ hleft) _ (sr _ hx) _ (sr _ hy)
            (by have := hl _ hleft; omega) (by omega)
          rw [delta_cross (hl _ hleft) (hr _ hx), delta_shift (hr _ hx) (hr _ hy),
            if_neg (by omega : ¬d < delta x y), hae] at hT
          exact ⟨hae ▸ hlt, hT⟩
        · simpa [Tree.leaves, cl, cr] using hcard.symm
        · intro a
          simp only [Tree.levels, Finset.mem_insert, Finset.mem_union]
          constructor
          · rintro (rfl | ha | ha)
            · exact ⟨left, sl _ hleft, _, sr _ hright,
                by have := hl _ hleft; omega, delta_cross (hl _ hleft) (hr _ hright)⟩
            · obtain ⟨x, hx, y, hy, hxy, he⟩ := (dl a).1 ha
              exact ⟨x, sl _ hx, y, sl _ hy, hxy, he⟩
            · obtain ⟨x, hx, y, hy, hxy, he⟩ := (dr a).1 ha
              exact ⟨2^d + x, sr _ hx, 2^d + y, sr _ hy, by omega,
                (delta_shift (hr _ hx) (hr _ hy)).trans he⟩
          · rintro ⟨x, hxS, y, hyS, hxy, he⟩
            rcases (hpart x).1 hxS with hx | ⟨x, hx, rfl⟩ <;>
              rcases (hpart y).1 hyS with hy | ⟨y, hy, rfl⟩
            · exact Or.inr (Or.inl ((dl a).2 ⟨x, hx, y, hy, hxy, he⟩))
            · exact Or.inl (he.symm.trans (delta_cross (hl _ hx) (hr _ hy)))
            · have := hl _ hy
              omega
            · exact Or.inr (Or.inr ((dr a).2 ⟨x, hx, y, hy, by omega,
                (delta_shift (hr _ hx) (hr _ hy)).symm.trans he⟩))
      · have hR0 := Finset.not_nonempty_iff_eq_empty.mp hRn
        have hSL : S = L := by simpa [hR0] using hdecomp
        exact ⟨l, gl, cl.trans (congrArg Finset.card hSL.symm), by simpa only [hSL] using dl⟩
    · have hL0 := Finset.not_nonempty_iff_eq_empty.mp hLn
      obtain ⟨x, hx⟩ := hs
      have hRn : R.Nonempty := by
        rcases (hpart x).1 hx with hx | ⟨y, hy, _⟩
        · exact (hLn ⟨x, hx⟩).elim
        · exact ⟨y, hy⟩
      obtain ⟨r, gr, cr, dr⟩ := ih hRn hr tr
      refine ⟨r, gr, cr.trans (by simpa [hL0] using hcard.symm), fun a => ?_⟩
      rw [dr]
      constructor
      · rintro ⟨x, hx, y, hy, hxy, he⟩
        exact ⟨2^d + x, sr _ hx, 2^d + y, sr _ hy, by omega,
          (delta_shift (hr _ hx) (hr _ hy)).trans he⟩
      · rintro ⟨x, hxS, y, hyS, hxy, he⟩
        rcases (hpart x).1 hxS with hx | ⟨x, hx, rfl⟩ <;>
          rcases (hpart y).1 hyS with hy | ⟨y, hy, rfl⟩
        · exact (hLn ⟨x, hx⟩).elim
        · exact (hLn ⟨x, hx⟩).elim
        · exact (hLn ⟨y, hy⟩).elim
        · exact ⟨x, hx, y, hy, by omega, (delta_shift (hr _ hx) (hr _ hy)).symm.trans he⟩

end RamseyTree

namespace RamseyTree

def Good (A B : ℕ → ℕ → Prop) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z →
    if delta x y < delta y z then A (delta x y) (delta y z)
    else B (delta y z) (delta x y)

private theorem exclusive_leaves {A B : ℕ → ℕ → Prop}
    (hd : ∀ i j, ¬ (A i j ∧ B i j)) (t : Tree) (hg : t.good A B) :
    t.leaves ≤ t.levels.card + 1 := by
  induction t with
  | leaf => simp [Tree.leaves,Tree.levels]
  | fork r l u il iu =>
    obtain ⟨gl,gu,hl,hu⟩ := hg
    have dis : Disjoint l.levels u.levels := Finset.disjoint_left.mpr
      (fun _ hi hj => hd _ r ⟨(hl _ hi).2,(hu _ hj).2⟩)
    have hr : r ∉ l.levels ∪ u.levels := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact (lt_irrefl r) (hl _ h).1
      · exact (lt_irrefl r) (hu _ h).1
    simp only [Tree.leaves,Tree.levels,Finset.card_insert_of_notMem hr,Finset.card_union_of_disjoint dis]
    have h₁ := il gl
    have h₂ := iu gu
    omega

theorem card_le_succ {A B : ℕ → ℕ → Prop} (hAB : ∀ i j, ¬ (A i j ∧ B i j))
    {d : ℕ} {S : Finset ℕ} (hd : ∀ x ∈ S, x < 2^d) (hg : Good A B S) : S.card ≤ d+1 := by
  by_cases hS : S.Nonempty
  · obtain ⟨t,ht,hc,hl⟩ := Tree.of_cube (A:=A) (B:=B) hS hd hg
    have sub : t.levels ⊆ Finset.range d := by
      intro i hi
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := (hl _).mp hi
      exact Finset.mem_range.mpr (delta_lt (hd _ hx) (hd _ hy) hxy)
    have h := exclusive_leaves hAB t ht
    have hs := Finset.card_le_card sub
    rw [Finset.card_range] at hs
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

end RamseyTree

namespace GraphRamsey

def Mono (c : ℕ → ℕ → Bool) (color : Bool) (T : Finset ℕ) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x < y → c x y = color

private theorem mono_singleton (c : ℕ → ℕ → Bool) (color : Bool) (p : ℕ) :
    Mono c color {p} := by
  intro x hx y hy hxy
  simp only [Finset.mem_singleton] at hx hy
  omega

private theorem extend_mono (c : ℕ → ℕ → Bool) (color : Bool) (p : ℕ)
    (T : Finset ℕ) (hT : Mono c color T)
    (hp : ∀ x ∈ T, x < p ∧ c x p = color) : Mono c color (insert p T) := by
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · exact (Nat.lt_irrefl _ hxy).elim
    · exact (Nat.lt_asymm hxy (hp y hy).1).elim
  · rcases hy with rfl | hy
    · exact (hp x hx).2
    · exact hT x hx y hy hxy

theorem ramsey_binom (c : ℕ → ℕ → Bool) (a b : ℕ) (S : Finset ℕ)
    (hS : (a + b).choose a ≤ S.card) :
    (∃ T ⊆ S, T.card = a + 1 ∧ Mono c true T) ∨
    (∃ T ⊆ S, T.card = b + 1 ∧ Mono c false T) := by
  induction a generalizing b S with
  | zero =>
    have hpos : 0 < S.card := by simpa using hS
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    exact Or.inl ⟨{p}, Finset.singleton_subset_iff.mpr hp, by simp, mono_singleton c true p⟩
  | succ a ihA =>
    induction b generalizing S with
    | zero =>
      have hpos : 0 < S.card := by simpa using hS
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
      exact Or.inr ⟨{p}, Finset.singleton_subset_iff.mpr hp, by simp, mono_singleton c false p⟩
    | succ b ihB =>
      have hsum : (a + b + 1).choose a + (a + b + 1).choose (a + 1) ≤ S.card := by
        rw [← Nat.choose_succ_succ]
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hS
      have hpos : 0 < S.card := by
        have hchoose : 0 < (a + b + 1).choose a := Nat.choose_pos (by omega)
        omega
      let p := S.max' (Finset.card_pos.mp hpos)
      have hp : p ∈ S := Finset.max'_mem _ _
      let R := (S.erase p).filter (fun x => c x p = true)
      let B := (S.erase p).filter (fun x => ¬ c x p = true)
      have hpartition : R.card + B.card = S.card - 1 := by
        dsimp [R, B]
        rw [Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem hp]
      have hsplit : (a + b + 1).choose a ≤ R.card ∨
          (a + b + 1).choose (a + 1) ≤ B.card := by omega
      have hlt : ∀ x ∈ S.erase p, x < p := by
        intro x hx
        obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
        exact lt_of_le_of_ne (Finset.le_max' _ _ hxS) hne
      have hRS : R ⊆ S := fun _ hx =>
        Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
      have hBS : B ⊆ S := fun _ hx =>
        Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1
      rcases hsplit with hR | hB
      · rcases ihA (b + 1) R (by simpa [Nat.add_assoc] using hR) with
          ⟨T, hTR, hcard, hmono⟩ | ⟨T, hTR, hcard, hmono⟩
        · have hpaint : ∀ x ∈ T, x < p ∧ c x p = true := by
            intro x hx
            obtain ⟨hxe, hcolor⟩ := Finset.mem_filter.mp (hTR hx)
            exact ⟨hlt x hxe, hcolor⟩
          have hpT : p ∉ T := fun hh => (Nat.lt_irrefl p) (hpaint p hh).1
          exact Or.inl ⟨insert p T, Finset.insert_subset hp (hTR.trans hRS),
            by rw [Finset.card_insert_of_notMem hpT, hcard], extend_mono c true p T hmono hpaint⟩
        · exact Or.inr ⟨T, hTR.trans hRS, hcard, hmono⟩
      · rcases ihB B (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hB) with
          ⟨T, hTB, hcard, hmono⟩ | ⟨T, hTB, hcard, hmono⟩
        · exact Or.inl ⟨T, hTB.trans hBS, hcard, hmono⟩
        · have hpaint : ∀ x ∈ T, x < p ∧ c x p = false := by
            intro x hx
            obtain ⟨hxe, hcolor⟩ := Finset.mem_filter.mp (hTB hx)
            exact ⟨hlt x hxe, Bool.eq_false_iff.mpr hcolor⟩
          have hpT : p ∉ T := fun hh => (Nat.lt_irrefl p) (hpaint p hh).1
          exact Or.inr ⟨insert p T, Finset.insert_subset hp (hTB.trans hBS),
            by rw [Finset.card_insert_of_notMem hpT, hcard], extend_mono c false p T hmono hpaint⟩

theorem choose_le_pow (a b : ℕ) : (a + b).choose a ≤ (a + b)^a :=
  Nat.choose_le_pow _ _

end GraphRamsey

namespace RamseyTree

theorem full_tree (A B : ℕ → ℕ → Prop) (S : Finset ℕ)
    (hab : ∀ x ∈ S, ∀ r ∈ S, x < r → A x r ∧ B x r) :
    ∃ t : Tree, t.levels = S ∧ t.leaves = 2^S.card ∧ Tree.good A B t := by
  classical
  revert hab
  refine Finset.strongInductionOn S ?_
  intro S ih hab
  by_cases hn : S.Nonempty
  · let r := S.max' hn
    have hr : r ∈ S := S.max'_mem hn
    let U := S.erase r
    have sub : U ⊂ S := Finset.erase_ssubset hr
    obtain ⟨t,ht,hl,hg⟩ := ih U sub (fun x hx y hy hxy => hab x (sub.subset hx) y (sub.subset hy) hxy)
    have hpred (x : ℕ) (hx : x ∈ t.levels) : x < r ∧ A x r ∧ B x r := by
      rw [ht] at hx
      obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hx
      have hlt := lt_of_le_of_ne (Finset.le_max' S x hmem) hne
      exact ⟨hlt,hab x hmem r hr hlt⟩
    refine ⟨.fork r t t, ?_, ?_, hg, hg, fun x hx => ⟨(hpred x hx).1,(hpred x hx).2.1⟩,
      fun x hx => ⟨(hpred x hx).1,(hpred x hx).2.2⟩⟩
    · simpa [Tree.levels,ht,U] using Finset.insert_erase hr
    · change t.leaves + t.leaves = _
      have hc : U.card + 1 = S.card := Finset.card_erase_add_one hr
      rw [hl, ← hc, pow_succ]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨.leaf,rfl,by simp [Tree.leaves],True.intro⟩

theorem palette_dichotomy (f : Bool → Bool → Fin 3) :
    (∃ b : Fin 3, ∀ e : Bool, f true e = b ∨ f false e = b) ∨
    (∃ e : Bool, f true e = f false e) := by
  revert f
  decide

end RamseyTree

namespace RamseyTree

/-- A high-index pigeonhole bound for every fixed compression of the four orientation/edge labels. -/
theorem compressed_tree (d a b k : ℕ) (hd : (a+b).choose a ≤ d)
    (had : k ≤ d+1) (ha : k ≤ 2^(a+1)) (hb : k ≤ b+2)
    (c : ℕ → ℕ → Bool) (f : Bool → Bool → Fin 3) :
    ∃ j : Fin 3, ∃ t : Tree, (∀ r ∈ t.levels, r < d) ∧ k ≤ t.leaves ∧
      Tree.good (fun x y => f true (c x y) = j) (fun x y => f false (c x y) = j) t := by
  rcases palette_dichotomy f with ⟨j,hj⟩ | ⟨e,he⟩
  · obtain ⟨t,hl,hc,hg⟩ := exists_tree _ _ (Finset.range d) (fun x _ y _ _ => hj (c x y))
    refine ⟨j,t,?_,?_,hg⟩
    · simp [hl]
    · simpa [hc] using had
  · let col (x y : ℕ) := decide (c x y = e)
    have hsize : (a+b).choose a ≤ (Finset.range d).card := by simpa using hd
    rcases GraphRamsey.ramsey_binom col a b (Finset.range d) hsize with ⟨S,hS,hcard,hm⟩ | ⟨S,hS,hcard,hm⟩
    · have h (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S) (hxy : x < y) : c x y = e :=
        of_decide_eq_true (hm x hx y hy hxy)
      obtain ⟨t,hl,hc,hg⟩ := full_tree (fun x y => f true (c x y) = f true e)
        (fun x y => f false (c x y) = f true e) S (by
          intro x hx y hy hxy
          rw [h x hx y hy hxy]
          exact ⟨rfl,he.symm⟩)
      exact ⟨_,t,fun r hr => Finset.mem_range.mp (hS (hl ▸ hr)),by simpa [hc,hcard] using ha,hg⟩
    · have h (x : ℕ) (hx : x ∈ S) (y : ℕ) (hy : y ∈ S) (hxy : x < y) : c x y = !e := by
        have hh : decide (c x y = e) = false := hm x hx y hy hxy
        cases hxy' : c x y <;> cases e <;> simp_all
      obtain ⟨t,hl,hc,hg⟩ := exists_tree (fun x y => f true (c x y) = f true (!e))
        (fun x y => f false (c x y) = f true (!e)) S (fun x hx y hy hxy => Or.inl (by rw [h x hx y hy hxy]))
      exact ⟨_,t,fun r hr => Finset.mem_range.mp (hS (hl ▸ hr)),by omega,hg⟩

end RamseyTree

namespace RamseyTree

open GraphRamsey

private theorem add_root (c : ℕ → ℕ → Bool) (e : Bool) (r : ℕ)
    (l t : Tree) (U : Finset ℕ) (hU : U ⊆ l.levels ∪ t.levels)
    (hc : Mono c e U) (hr : ∀ x ∈ U, x < r ∧ c x r = e) :
    insert r U ⊆ (Tree.fork r l t).levels ∧ Mono c e (insert r U) ∧
      (insert r U).card = U.card + 1 := by
  have hrU : r ∉ U := fun h => (Nat.lt_irrefl r) (hr r h).1
  refine ⟨Finset.insert_subset_insert r hU, ?_, Finset.card_insert_of_notMem hrU⟩
  intro x hx y hy hxy
  rw [Finset.mem_insert] at hx hy
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · exact (Nat.lt_irrefl _ hxy).elim
    · exact (Nat.lt_asymm hxy (hr y hy).1).elim
  · rcases hy with rfl | hy
    · exact (hr x hx).2
    · exact hc x hx y hy hxy

theorem mono_path_pow (c : ℕ → ℕ → Bool) (e : Bool) (t : Tree)
    (h : t.good (fun x y => c x y = e) (fun x y => c x y = e)) :
    ∃ U ⊆ t.levels, Mono c e U ∧ t.leaves ≤ 2 ^ U.card := by
  induction t with
  | leaf => exact ⟨∅, by simp, by simp [Mono], by simp [Tree.leaves]⟩
  | fork r l t ihl iht =>
    obtain ⟨hl, ht, hrl, hrt⟩ := h
    by_cases hle : t.leaves ≤ l.leaves
    · obtain ⟨U, hU, hc, hn⟩ := ihl hl
      obtain ⟨hSub, hMono, hCard⟩ :=
        add_root c e r l t U (hU.trans Finset.subset_union_left) hc fun x hx => hrl x (hU hx)
      refine ⟨insert r U, hSub, hMono, ?_⟩
      rw [Tree.leaves, hCard, pow_succ]
      omega
    · obtain ⟨U, hU, hc, hn⟩ := iht ht
      obtain ⟨hSub, hMono, hCard⟩ :=
        add_root c e r l t U (hU.trans Finset.subset_union_right) hc fun x hx => hrt x (hU hx)
      refine ⟨insert r U, hSub, hMono, ?_⟩
      rw [Tree.leaves, hCard, pow_succ]
      omega

private theorem leaves_eq_one_of_levels_empty (t : Tree) (h : ∀ x ∈ t.levels, False) :
    t.leaves = 1 := by
  cases t with
  | leaf => rfl
  | fork r l t => exact (h r (by simp [Tree.levels])).elim

theorem mono_path_left (c : ℕ → ℕ → Bool) (e : Bool) (t : Tree)
    (h : t.good (fun x y => c x y = e) (fun _ _ => False)) :
    ∃ U ⊆ t.levels, Mono c e U ∧ t.leaves ≤ U.card + 1 := by
  induction t with
  | leaf => exact ⟨∅, by simp, by simp [Mono], by simp [Tree.leaves]⟩
  | fork r l t ihl _ =>
    obtain ⟨hl, _, hrl, hrt⟩ := h
    have ht : t.leaves = 1 := leaves_eq_one_of_levels_empty t fun x hx => (hrt x hx).2
    obtain ⟨U, hU, hc, hn⟩ := ihl hl
    obtain ⟨hSub, hMono, hCard⟩ :=
      add_root c e r l t U (hU.trans Finset.subset_union_left) hc fun x hx => hrl x (hU hx)
    exact ⟨insert r U, hSub, hMono, by simpa [Tree.leaves, ht, hCard] using Nat.succ_le_succ hn⟩

theorem mono_path_right (c : ℕ → ℕ → Bool) (e : Bool) (t : Tree)
    (h : t.good (fun _ _ => False) (fun x y => c x y = e)) :
    ∃ U ⊆ t.levels, Mono c e U ∧ t.leaves ≤ U.card + 1 := by
  induction t with
  | leaf => exact ⟨∅, by simp, by simp [Mono], by simp [Tree.leaves]⟩
  | fork r l t _ iht =>
    obtain ⟨_, ht, hrl, hrt⟩ := h
    have hl : l.leaves = 1 := leaves_eq_one_of_levels_empty l fun x hx => (hrl x hx).2
    obtain ⟨U, hU, hc, hn⟩ := iht ht
    obtain ⟨hSub, hMono, hCard⟩ :=
      add_root c e r l t U (hU.trans Finset.subset_union_right) hc fun x hx => hrt x (hU hx)
    exact ⟨insert r U, hSub, hMono,
      by simpa [Tree.leaves, hl, hCard, Nat.add_comm 1 t.leaves] using Nat.succ_le_succ hn⟩

end RamseyTree

namespace RamseyTree
open GraphRamsey

/-- The binary triple colouring obtained by applying a single table to orientation and edge colour. -/
def TripleMono (c : ℕ → ℕ → Bool) (f : Bool → Bool → Fin 3) (j : Fin 3)
    (S : Finset ℕ) : Prop :=
  Good (fun i r => f true (c i r) = j) (fun i r => f false (c i r) = j) S

theorem good_map {A B C D : ℕ → ℕ → Prop} (t : Tree) (h : t.good A B)
    (left : ∀ i j, A i j → C i j) (right : ∀ i j, B i j → D i j) : t.good C D := by
  induction t with
  | leaf => trivial
  | fork r l t il it =>
    exact ⟨il h.1,it h.2.1,fun x hx => ⟨(h.2.2.1 x hx).1,left _ _ (h.2.2.1 x hx).2⟩,
      fun x hx => ⟨(h.2.2.2 x hx).1,right _ _ (h.2.2.2 x hx).2⟩⟩

theorem compressed_clique (d a b k : ℕ) (hd : (a+b).choose a ≤ d)
    (had : k ≤ d+1) (ha : k ≤ 2^(a+1)) (hb : k ≤ b+2)
    (c : ℕ → ℕ → Bool) (f : Bool → Bool → Fin 3) :
    ∃ j S, (∀ x ∈ S, x < 2^d) ∧ k ≤ S.card ∧ TripleMono c f j S := by
  obtain ⟨j,t,ht,hcard,hg⟩ := compressed_tree d a b k hd had ha hb c f
  obtain ⟨S,hs,hc,_,hm⟩ := Tree.realize hg ht
  exact ⟨j,S,hs,hc ▸ hcard,hm⟩

/-- Explicit quasi-polynomial dimension cutoff at dyadic clique sizes. -/
theorem dyadic_cutoff (s d : ℕ) (hd : 2^(s*(s+1)) ≤ d)
    (c : ℕ → ℕ → Bool) (f : Bool → Bool → Fin 3) :
    ∃ j S, (∀ x ∈ S, x < 2^d) ∧ 2^s ≤ S.card ∧ TripleMono c f j S := by
  have ht : s ≤ 2^s := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hb : s + 2^s ≤ 2^(s+1) := by rw [pow_succ]; omega
  have hchoose : (s+2^s).choose s ≤ d := calc
    _ ≤ (s+2^s)^s := choose_le_pow s (2^s)
    _ ≤ (2^(s+1))^s := Nat.pow_le_pow_left hb _
    _ = 2^(s*(s+1)) := by rw [← pow_mul, mul_comm]
    _ ≤ d := hd
  have hle : 2^s ≤ 2^(s*(s+1)) := Nat.pow_le_pow_right (by decide) (by nlinarith)
  apply compressed_clique d s (2^s) (2^s) hchoose (by omega) _ (by omega) c f
  rw [pow_succ]; omega

/-- When no edge colour collapses its two orientations, the maximum size is exactly d+1. -/
theorem oriented_exact (d : ℕ) (c : ℕ → ℕ → Bool) (f : Bool → Bool → Fin 3)
    (hf : ∀ v, f true v ≠ f false v) :
    (∃ j S, (∀ x ∈ S, x < 2^d) ∧ S.card = d+1 ∧ TripleMono c f j S) ∧
    (∀ j S, (∀ x ∈ S, x < 2^d) → TripleMono c f j S → S.card ≤ d+1) := by
  obtain hh | ⟨v,hv⟩ := palette_dichotomy f
  · obtain ⟨j,hj⟩ := hh
    obtain ⟨t,hl,hc,hg⟩ := exists_tree _ _ (Finset.range d) (fun x _ y _ _ => hj (c x y))
    have hlt : ∀ r ∈ t.levels, r < d := by simp [hl]
    obtain ⟨S,hs,hS,_,hm⟩ := Tree.realize hg hlt
    refine ⟨⟨j,S,hs,by simp [hS,hc],hm⟩,?_⟩
    intro j U hU hmono
    exact card_le_succ (A := fun x y => f true (c x y) = j) (B := fun x y => f false (c x y) = j)
      (fun x y h => hf _ (h.1.trans h.2.symm)) hU hmono
  · exact (hf v hv).elim

/-- The Conlon–Fox–Sudakov palette: merge the two orientations on edges of colour e. -/
def columnPalette (e u v : Bool) : Fin 3 := if v = e then 0 else if u then 1 else 2

end RamseyTree

namespace RamseyTree

/-- Exact inverse for the column merge of Conlon, Fox and Sudakov (Theorem 4.1). -/
theorem column_exact (d k : ℕ) (e : Bool) (c : ℕ → ℕ → Bool) :
    (∃ j S, (∀ x ∈ S, x < 2^d) ∧ k ≤ S.card ∧ TripleMono c (columnPalette e) j S) ↔
    (∃ U ⊆ Finset.range d, GraphRamsey.Mono c e U ∧ k ≤ 2^U.card) ∨
    (∃ U ⊆ Finset.range d, GraphRamsey.Mono c (!e) U ∧ k ≤ U.card+1) := by
  constructor
  · rintro ⟨j,S,hs,hcard,hmono⟩
    by_cases hem : S.Nonempty
    · obtain ⟨t,hg,hc,hl⟩ := Tree.of_cube (A := fun i r => columnPalette e true (c i r) = j) (B := fun i r => columnPalette e false (c i r) = j) hem hs hmono
      have sub : t.levels ⊆ Finset.range d := by
        intro r hr
        obtain ⟨x,hx,y,hy,hxy,rfl⟩ := (hl r).mp hr
        exact Finset.mem_range.mpr (delta_lt (hs x hx) (hs y hy) hxy)
      fin_cases j
      · have hg' := good_map t hg (C := fun x y => c x y = e) (D := fun x y => c x y = e)
            (by intro i j; cases e <;> cases c i j <;> decide)
            (by intro i j; cases e <;> cases c i j <;> decide)
        obtain ⟨U,hu,hm,hb⟩ := mono_path_pow c e t hg'
        exact Or.inl ⟨U,hu.trans sub,hm,by omega⟩
      · have hg' := good_map t hg (C := fun x y => c x y = !e) (D := fun _ _ => False)
            (by intro i j; cases e <;> cases c i j <;> decide)
            (by intro i j; cases e <;> cases c i j <;> decide)
        obtain ⟨U,hu,hm,hb⟩ := mono_path_left c (!e) t hg'
        exact Or.inr ⟨U,hu.trans sub,hm,by omega⟩
      · have hg' := good_map t hg (C := fun _ _ => False) (D := fun x y => c x y = !e)
            (by intro i j; cases e <;> cases c i j <;> decide)
            (by intro i j; cases e <;> cases c i j <;> decide)
        obtain ⟨U,hu,hm,hb⟩ := mono_path_right c (!e) t hg'
        exact Or.inr ⟨U,hu.trans sub,hm,by omega⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem, Finset.card_empty] at hcard
      exact Or.inl ⟨∅,Finset.empty_subset _,by simp [GraphRamsey.Mono],by simp; omega⟩
  · rintro (⟨U,hu,hm,hsize⟩ | ⟨U,hu,hm,hsize⟩)
    · obtain ⟨t,hl,hc,hg⟩ := full_tree (fun x y => columnPalette e true (c x y) = 0)
          (fun x y => columnPalette e false (c x y) = 0) U (by
            intro x hx y hy hxy
            simp [columnPalette, hm x hx y hy hxy])
      obtain ⟨S,hs,hS,_,hh⟩ := Tree.realize hg (fun r hr => Finset.mem_range.mp (hu (hl ▸ hr)))
      exact ⟨0,S,hs,by omega,hh⟩
    · obtain ⟨t,hl,hc,hg⟩ := exists_tree (fun x y => columnPalette e true (c x y) = 1)
          (fun x y => columnPalette e false (c x y) = 1) U (by
            intro x hx y hy hxy
            left
            rw [hm x hx y hy hxy]
            cases e <;> decide)
      obtain ⟨S,hs,hS,_,hh⟩ := Tree.realize hg (fun r hr => Finset.mem_range.mp (hu (hl ▸ hr)))
      exact ⟨1,S,hs,by omega,hh⟩

end RamseyTree
