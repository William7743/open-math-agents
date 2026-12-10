import Labels

namespace MinorLabels

theorem model_refl {k : ℕ} (A : Colored k) : Model A A := by
  refine ⟨fun x => {x}, ?_, ?_, ?_, ?_⟩
  · intro x
    have : Nonempty ({x} : Set (Fin A.n)) := ⟨⟨x, rfl⟩⟩
    exact SimpleGraph.Connected.of_subsingleton
  · intro x y h
    exact Set.disjoint_singleton.mpr h
  · intro x y h
    exact ⟨x, rfl, y, rfl, h⟩
  · intro x
    exact ⟨x, rfl, rfl⟩

/-- A path through connected branch sets lifts through any chosen endpoints
of the first and last sets, using the witnessing edge at each step. -/
theorem connected_union {U V : Type*} (G : SimpleGraph U) (H : SimpleGraph V)
    (S : Set U) (P : U → Set V) (hc : (G.induce S).Connected)
    (hp : ∀ u, (H.induce (P u)).Connected)
    (he : ∀ u v, G.Adj u v → ∃ a ∈ P u, ∃ b ∈ P v, H.Adj a b) :
    (H.induce {z | ∃ u ∈ S, z ∈ P u}).Connected := by
  let T : Set V := {z | ∃ u ∈ S, z ∈ P u}
  have inc (u : S) : P u ⊆ T := fun _ hz => ⟨u, u.property, hz⟩
  have same (u : S) (a b : T) (ha : a.val ∈ P u) (hb : b.val ∈ P u) :
      (H.induce T).Reachable a b :=
    ((hp u).preconnected ⟨a, ha⟩ ⟨b, hb⟩).map (SimpleGraph.induceHomOfLE H (inc u)).toHom
  have lift {u v : S} (w : (G.induce S).Walk u v) :
      ∀ a b : T, a.val ∈ P u → b.val ∈ P v → (H.induce T).Reachable a b := by
    induction w with
    | nil => exact same _
    | @cons u v t huv _ ih =>
      intro a b ha hb
      obtain ⟨x,hx,y,hy,hxy⟩ := he _ _ huv
      let x' : T := ⟨x, inc u hx⟩
      let y' : T := ⟨y, inc v hy⟩
      have cross : (H.induce T).Adj x' y' := hxy
      exact ((same u a x' ha hx).trans cross.reachable).trans (ih y' b hy hb)
  obtain ⟨u⟩ := hc.nonempty
  obtain ⟨x⟩ := (hp u).nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨x, inc u x.property⟩, ?_⟩
  intro y
  obtain ⟨v, hv, hy⟩ := y.property
  obtain ⟨w⟩ := hc.preconnected u ⟨v,hv⟩
  exact lift w _ _ x.property hy

theorem model_trans {k : ℕ} {A B C : Colored k} (hab : Model A B) (hbc : Model B C) :
    Model A C := by
  obtain ⟨P, pc, pd, pe, pl⟩ := hab
  obtain ⟨Q, qc, qd, qe, ql⟩ := hbc
  refine ⟨fun x => {z | ∃ u ∈ P x, z ∈ Q u}, ?_, ?_, ?_, ?_⟩
  · intro x
    exact connected_union B.graph C.graph (P x) Q (pc x) qc qe
  · intro x y hxy
    apply Set.disjoint_left.mpr
    rintro z ⟨u,hu,hzu⟩ ⟨v,hv,hzv⟩
    have huv : u ≠ v := fun eq => Set.disjoint_left.mp (pd hxy) hu (eq ▸ hv)
    exact Set.disjoint_left.mp (qd huv) hzu hzv
  · intro x y h
    obtain ⟨u,hu,v,hv,e⟩ := pe _ _ h
    obtain ⟨a,ha,b,hb,e'⟩ := qe _ _ e
    exact ⟨a,⟨u,hu,ha⟩,b,⟨v,hv,hb⟩,e'⟩
  · intro x
    obtain ⟨u,hu,e⟩ := pl x
    obtain ⟨a,ha,e'⟩ := ql u
    exact ⟨a,⟨u,hu,ha⟩,e'.trans e⟩

end MinorLabels

