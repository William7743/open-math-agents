import GrowthCert
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace OMA.S_oeis_a392363
open Finset

def neighbours (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1,p.2-1),(p.1,p.2+1),(p.1 + (if (p.1+p.2)%2=0 then 1 else -1),p.2)}

theorem mem_neighbours (p q : ℤ × ℤ) : q ∈ neighbours p ↔ G.Adj p q := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  simp only [neighbours,mem_insert,mem_singleton,Prod.mk.injEq,G,SimpleGraph.fromRel_adj,
    ne_eq,even_iff_two_dvd]
  split <;> omega

def rootedCatalogue : ℕ → Finset (Finset (ℤ × ℤ))
  | 0 => {{(0,0)}}
  | k+1 => (rootedCatalogue k).biUnion fun S =>
    ((S.biUnion neighbours) \ S).image fun v => insert v S

theorem mem_rootedCatalogue (k : ℕ) (P : Finset (ℤ × ℤ)) :
    P ∈ rootedCatalogue k ↔ (0,0) ∈ P ∧ IsPoly P ∧ P.card=k+1 := by
  induction k generalizing P with
  | zero =>
    simp only [rootedCatalogue, mem_singleton, Nat.zero_add]
    constructor
    · rintro rfl
      refine ⟨by simp,?_,by simp⟩
      unfold IsPoly
      let T : Finset (ℤ × ℤ) := {(0,0)}
      have : Nonempty T := ⟨⟨(0,0),Finset.mem_singleton_self _⟩⟩
      have : Subsingleton T := ⟨fun x y => Subtype.ext ((Finset.mem_singleton.mp x.property).trans
        (Finset.mem_singleton.mp y.property).symm)⟩
      exact @SimpleGraph.Connected.of_subsingleton T (G.induce (T : Set _)) ‹Nonempty T› ‹Subsingleton T›
    · rintro ⟨hz,_,hc⟩
      obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp hc
      have h : (0,0) = p := Finset.mem_singleton.mp hz
      rw [h]
  | succ k ih =>
    change P ∈ (rootedCatalogue k).biUnion _ ↔ _
    constructor
    · intro hp
      obtain ⟨S,hS,hp⟩ := mem_biUnion.mp hp
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
      obtain ⟨hz,poly,hs⟩ := (ih S).mp hS
      obtain ⟨hvn,hnot⟩ := mem_sdiff.mp hv
      obtain ⟨w,hw,hadj⟩ := mem_biUnion.mp hvn
      have conn := SimpleGraph.connected_induce_union
        (show (G.induce ({v} : Set _)).Preconnected from .of_subsingleton) poly.preconnected
        (Set.mem_singleton v) (show w ∈ (S : Set _) from hw) ((mem_neighbours w v).mp hadj).symm
      refine ⟨mem_insert_of_mem hz,?_,by rw [card_insert_of_notMem hnot,hs]⟩
      unfold IsPoly
      rw [Finset.coe_insert, ← Set.singleton_union]
      exact conn
    · rintro ⟨hz,poly,hc⟩
      obtain ⟨v,hv,hn,pS,w,hw,hadj⟩ :=
        exists_erase_isPoly poly (by omega) hz
      have hS := (ih (P.erase v)).mpr ⟨mem_erase.mpr ⟨Ne.symm hn,hz⟩,pS,
        by rw [card_erase_of_mem hv,hc]; omega⟩
      exact mem_biUnion.mpr ⟨P.erase v,hS,mem_image.mpr ⟨v,
        mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨w,hw,(mem_neighbours w v).mpr hadj.symm⟩,
          notMem_erase _ _⟩,insert_erase hv⟩⟩

end OMA.S_oeis_a392363
#print axioms OMA.S_oeis_a392363.mem_rootedCatalogue
