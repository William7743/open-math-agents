import OMAReductions.R_mo_285963_R1_H1_R1

/-!
# A three-exchange path in the punctured Hamming cube

Credit: @William7743. Based on the question of karpasi (MathOverflow 285963),
@UlteriorAI's parent reduction and the three-exchange target proposed by
@TheBeems in PR 242614. The restriction count and first exchange adapt
the arguments of meeting_cube and two_exchanges in the parent.

Prescribe one axis c to exchange last. Group the active slice by the
bits on (A \ D) minus c. There are strictly fewer than two deletions
per group on average. In a group with at most one deletion, choose
the c bit and the final incoming axis j to miss this deletion in
both of the last two faces. The penultimate face meets the starting
face at the chosen anchor. They are only two exchanges apart.
-/

namespace William7743.ThreeExchanges

open Finset
open scoped Classical

def face {ι : Type} (D : Finset ι) (x : ι → Bool) : Set (ι → Bool) :=
  {y | ∀ t, t ∉ D → y t = x t}

def intact {ι : Type} (S : Finset (ι → Bool)) (k : ℕ) (C : Set (ι → Bool)) : Prop :=
  (∃ F : Finset ι, ∃ z, F.card = k ∧ C = face F z) ∧ ∀ v ∈ C, v ∉ S

def step {ι : Type} (S : Finset (ι → Bool)) (k : ℕ) (C C' : Set (ι → Bool)) : Prop :=
  intact S k C ∧ intact S k C' ∧
    ∃ F : Finset ι, ∃ z, F.card = k - 1 ∧ face F z ⊆ C ∧ face F z ⊆ C'

/-- The active slice has strictly fewer deletions than A-fibres.
The restriction argument follows @UlteriorAI's meeting_cube in the parent. -/
theorem sparse_slab {ι : Type} [DecidableEq ι] {S : Finset (ι → Bool)} {A D : Finset (ι)}
    (cards : A.card = D.card) {w : ι → Bool} (hw : ∀ v ∈ face A w, v ∉ S)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, v ∈ face A u → u = v)
    {c : ι} (hc : c ∈ A \ D) :
    ∃ z ∈ face A w, ∀ u ∈ S, u ∈ face (insert c D) z →
      ∀ v ∈ S, v ∈ face (insert c D) z → u = v := by
  classical
  let P := S.filter (fun u => u ∈ face (A ∪ D) w)
  let bits (E : Finset (ι)) (u : P) : E → Bool := fun i => u.val i.val
  have hP (u : P) : u.val ∈ S ∧ u.val ∈ face (A ∪ D) w := mem_filter.mp u.property
  have size : Fintype.card P < Fintype.card (↥(D \ A) → Bool) := by
    apply Fintype.card_lt_of_injective_not_surjective (bits (D \ A))
    · intro u v he
      apply Subtype.ext
      apply hinj u.val (hP u).1 v.val (hP v).1
      intro t hA
      by_cases hD : t ∈ D
      · exact (congrFun he ⟨t, mem_sdiff.mpr ⟨hD, hA⟩⟩).symm
      · have ht : t ∉ A ∪ D := by simp [hA, hD]
        exact ((hP v).2 t ht).trans ((hP u).2 t ht).symm
    · intro hs
      obtain ⟨u, hu⟩ := hs (fun i => w i.val)
      apply hw u.val _ (hP u).1
      intro t hA
      by_cases hD : t ∈ D
      · exact congrFun hu ⟨t, mem_sdiff.mpr ⟨hD, hA⟩⟩
      · exact (hP u).2 t (by simp [hA, hD])
  let E := (A \ D).erase c
  have bound : Fintype.card P < Fintype.card (↥E → Bool) * 2 := by
    have he : E.card + 1 = (D \ A).card :=
      (card_erase_add_one hc).trans (card_sdiff_comm cards)
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool] at size ⊢
    rwa [← he, pow_succ] at size
  obtain ⟨b, hb⟩ := Fintype.exists_card_fiber_lt_of_card_lt_mul (bits E) bound
  let z (t : ι) := if h : t ∈ E then b ⟨t, h⟩ else w t
  have hz : z ∈ face A w := fun t ht => by simp [z, E, ht]
  have mem (v) (hs : v ∈ S) (hv : v ∈ face (insert c D) z) :
      ∃ p : P, p.val = v ∧ bits E p = b := by
    have hvP : v ∈ P := by
      refine mem_filter.mpr ⟨hs, ?_⟩
      intro t ht
      have ha : t ∉ A := fun h => ht (mem_union_left _ h)
      have hd : t ∉ D := fun h => ht (mem_union_right _ h)
      have hne : t ≠ c := by rintro rfl; exact ha (mem_sdiff.mp hc).1
      exact (hv t (by simp [hne, hd])).trans (hz t ha)
    refine ⟨⟨v, hvP⟩, rfl, ?_⟩
    funext t
    obtain ⟨hne, ht⟩ := mem_erase.mp t.property
    have hd := (mem_sdiff.mp ht).2
    exact (hv t.val (by simp [hne, hd])).trans (by simp only [z, dif_pos t.property])
  refine ⟨z, hz, ?_⟩
  intro u hu hzu v hv hzv
  obtain ⟨p, rfl, hp⟩ := mem u hu hzu
  obtain ⟨q, rfl, hq⟩ := mem v hv hzv
  have hpq := card_le_one.mp (Nat.le_of_lt_succ hb) p (by simp [hp]) q (by simp [hq])
  exact congrArg Subtype.val hpq

/-- Whichever last axis c is prescribed, there are adjacent intact faces
at the last two levels of the exchange, both meeting the starting face. -/
theorem exit_pair {ι : Type} [DecidableEq ι] {S : Finset (ι → Bool)} {A D : Finset (ι)}
    (cards : A.card = D.card) {w : ι → Bool} (hw : ∀ v ∈ face A w, v ∉ S)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, v ∈ face A u → u = v)
    {c : ι} (hc : c ∈ A \ D) :
    ∃ z ∈ face A w, ∃ j ∈ D \ A, (∀ v ∈ face D z, v ∉ S) ∧
      (∀ v ∈ face (insert c (D.erase j)) z, v ∉ S) := by
  obtain ⟨x, hx, hu⟩ := sparse_slab cards hw hinj hc
  obtain ⟨hca, hcd⟩ := mem_sdiff.mp hc
  by_cases h : ∃ u ∈ S, u ∈ face (insert c D) x
  · obtain ⟨u, hus, hux⟩ := h
    obtain ⟨j, hj, hneq⟩ : ∃ j ∈ D \ A, u j ≠ w j := by
      by_contra! hall
      apply hw u _ hus
      intro t ht
      by_cases hd : t ∈ D
      · exact hall t (mem_sdiff.mpr ⟨hd, ht⟩)
      · have htc : t ≠ c := by rintro rfl; contradiction
        exact (hux t (by simp [htc, hd])).trans (hx t ht)
    let z := Function.update x c (!u c)
    have hz : z ∈ face A w := by
      intro t ht
      have htc : t ≠ c := by rintro rfl; contradiction
      simpa [z, htc] using hx t ht
    have only (F : Finset (ι)) (hf : F ⊆ insert c D)
        (v) (hv : v ∈ face F z) (hs : v ∈ S) : u = v := by
      apply hu u hus hux v hs
      intro t ht
      have htc : t ≠ c := by rintro rfl; simp at ht
      exact (hv t (fun h => ht (hf h))).trans (by simp [z, htc])
    refine ⟨z, hz, j, hj, ?_, ?_⟩
    · intro v hv hs
      have he := only D (subset_insert _ _) v hv hs
      have hbit := (congrFun he c).trans (hv c hcd)
      simp [z] at hbit
    · intro v hv hs
      have he := only _ (insert_subset_insert c (erase_subset _ _)) v hv hs
      have hja := (mem_sdiff.mp hj).2
      have hjc : j ≠ c := by rintro rfl; contradiction
      exact hneq ((congrFun he j).trans ((hv j (by simp [hjc])).trans (hz j hja)))
  · have hp : 0 < (D \ A).card := by
      rw [card_sdiff_comm cards.symm]
      exact card_pos.mpr ⟨c, hc⟩
    obtain ⟨j, hj⟩ := card_pos.mp hp
    have clean (F : Finset (ι)) (hf : F ⊆ insert c D) (v) (hv : v ∈ face F x)
        (hs : v ∈ S) : False :=
      h ⟨v, hs, fun t ht => hv t (fun ht' => ht (hf ht'))⟩
    exact ⟨x, hx, j, hj, clean D (subset_insert _ _),
      clean _ (insert_subset_insert c (erase_subset _ _))⟩

/-- Given a common anchor and an intact destination one can always
make the first exchange, with the new axis prescribed. -/
theorem first_step {ι : Type} [DecidableEq ι] {S : Finset (ι → Bool)} {A E : Finset (ι)}
    {z : ι → Bool} (ha : ∀ v ∈ face A z, v ∉ S)
    (he : ∀ v ∈ face E z, v ∉ S)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, v ∈ face A u → u = v)
    (hp : (A \ E).Nonempty) {j : ι} (hj : j ∈ E \ A) :
    ∃ i ∈ A \ E, ∀ v ∈ face (insert j (A.erase i)) z, v ∉ S := by
  have hjA := (mem_sdiff.mp hj).2
  have hjE := (mem_sdiff.mp hj).1
  have hjbit (u) (hs : u ∈ S) (hu : u ∈ face (insert j A) z) : u j ≠ z j := by
    intro h
    apply ha u _ hs
    intro t ht
    by_cases heq : t = j
    · exact heq.symm ▸ h
    · exact hu t (by simp [ht, heq])
  by_cases h : ∃ u ∈ S, u ∈ face (insert j A) z
  · obtain ⟨u, hus, hu⟩ := h
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ A \ E, u i ≠ z i := by
      by_contra! hall
      apply he u _ hus
      intro t ht
      by_cases hta : t ∈ A
      · exact hall t (mem_sdiff.mpr ⟨hta, ht⟩)
      · have htj : t ≠ j := by rintro rfl; contradiction
        exact hu t (by simp [hta, htj])
    refine ⟨i, hi, ?_⟩
    intro v hv hvs
    have hv' : v ∈ face (insert j A) z := fun t ht =>
      hv t (fun h => ht (insert_subset_insert j (erase_subset i A) h))
    have huv : u = v := by
      apply hinj u hus v hvs
      intro t ht
      by_cases htj : t = j
      · subst t
        have h₁ := hjbit u hus hu
        have h₂ := hjbit v hvs hv'
        cases h₃ : u j <;> cases h₄ : v j <;> cases h₅ : z j <;> simp_all
      · exact (hv' t (by simp [ht, htj])).trans (hu t (by simp [ht, htj])).symm
    have hij : i ≠ j := fun h => (mem_sdiff.mp hi).2 (h.symm ▸ hjE)
    exact hne ((congrFun huv i).trans (hv i (by simp [hij])))
  · obtain ⟨i, hi⟩ := hp
    exact ⟨i, hi, fun v hv hs => h ⟨v, hs, fun t ht =>
      hv t (fun h => ht (insert_subset_insert j (erase_subset i A) h))⟩⟩

theorem exchange_edge {ι : Type} [DecidableEq ι] {k : ℕ} {S : Finset (ι → Bool)} {A B : Finset (ι)}
    {z : ι → Bool} (hA : A.card = k) (hB : B.card = k)
    (ha : ∀ v ∈ face A z, v ∉ S) (hb : ∀ v ∈ face B z, v ∉ S)
    (hd : (A \ B).card = 1) : step S k (face A z) (face B z) := by
  have := card_sdiff_add_card_inter A B
  refine ⟨⟨⟨A, z, hA, rfl⟩, ha⟩, ⟨⟨B, z, hB, rfl⟩, hb⟩, A ∩ B, z, by omega, ?_, ?_⟩
  · exact fun _ hy t ht => hy t (fun h => ht (mem_inter.mp h).1)
  · exact fun _ hy t ht => hy t (fun h => ht (mem_inter.mp h).2)

/-- Three exchanges suffice in every dimension, even without maximality of S. -/
theorem three_exchanges {ι : Type} [DecidableEq ι] {k : ℕ} {S : Finset (ι → Bool)} {A D : Finset (ι)}
    (hA : A.card = k) (hD : D.card = k) {w : ι → Bool}
    (hw : ∀ v ∈ face A w, v ∉ S)
    (hinj : ∀ u ∈ S, ∀ v ∈ S, v ∈ face A u → u = v)
    (hd : (A \ D).card = 3) :
    ∃ z, intact S k (face D z) ∧
      Relation.ReflTransGen (step S k) (face A w) (face D z) := by
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (A \ D).card by omega)
  obtain ⟨z, hz, j, hj, hdz, hez⟩ := exit_pair (hA.trans hD.symm) hw hinj hc
  have hsame : face A w = face A z := by
    ext v
    exact ⟨fun h t ht => (h t ht).trans (hz t ht).symm,
      fun h t ht => (h t ht).trans (hz t ht)⟩
  rw [hsame] at hw ⊢
  obtain ⟨hca, hcd⟩ := mem_sdiff.mp hc
  obtain ⟨hjd, hja⟩ := mem_sdiff.mp hj
  let E := insert c (D.erase j)
  have hE : E.card = k := by
    rw [show E = insert c (D.erase j) from rfl, card_insert_of_notMem
      (fun h => hcd (mem_of_mem_erase h)), card_erase_add_one hjd, hD]
  have hAE : (A \ E).card = 2 := by
    have heq : A \ E = (A \ D).erase c := by ext t; simp [E]; grind
    rw [heq, card_erase_of_mem hc, hd]
  have hEA : (E \ A).card = 2 := (card_sdiff_comm (hE.trans hA.symm)).trans hAE
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (E \ A).card by omega)
  obtain ⟨i, hi, hbz⟩ := first_step hw hez hinj
    (card_pos.mp (show 0 < (A \ E).card by omega)) hb
  obtain ⟨hia, hie⟩ := mem_sdiff.mp hi
  obtain ⟨hbe, hba⟩ := mem_sdiff.mp hb
  let B := insert b (A.erase i)
  have hB : B.card = k := by
    rw [show B = insert b (A.erase i) from rfl, card_insert_of_notMem
      (fun h => hba (mem_of_mem_erase h)), card_erase_add_one hia, hA]
  have hAB : (A \ B).card = 1 := by
    have heq : A \ B = {i} := by ext t; simp [B]; grind
    rw [heq, card_singleton]
  have hBE : (B \ E).card = 1 := by
    have heq : B \ E = (A \ E).erase i := by ext t; simp [B]; grind
    rw [heq, card_erase_of_mem hi, hAE]
  have hED : (E \ D).card = 1 := by
    have heq : E \ D = {c} := by ext t; simp [E]; grind
    rw [heq, card_singleton]
  refine ⟨z, ⟨⟨D, z, hD, rfl⟩, hdz⟩, ?_⟩
  exact ((Relation.ReflTransGen.single (exchange_edge hA hB hw hbz hAB)).tail
    (exchange_edge hB hE hbz hez hBE)).tail (exchange_edge hE hD hez hdz hED)

end William7743.ThreeExchanges

theorem OMA.solution : OMA.R_mo_285963_R1_H1_R1.H1 := by
  intro ι _ _ A D hA hD hdis _ S w
  dsimp only
  intro hinj hw
  have hd : (A \ D).card = 3 := by rw [Finset.sdiff_eq_self_of_disjoint hdis, hA]
  exact William7743.ThreeExchanges.three_exchanges
    (S := S) (w := w) hA hD hw hinj hd
