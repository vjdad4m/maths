import HallDeficiency
import MatchingOneCenter
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.VertexCover

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem partial_matching_le {M : Family V} (m : IsMaximum G M)
    (A : Finset V) (P : Finset A) (f : P→V) (inj : Function.Injective f)
    (adj : ∀ x,G.Adj x.val.val (f x)) (off : ∀ x,f x∉A) : P.card≤M.card := by
  let pair (x : P) : Finset V := {x.val.val,f x}
  have xl (x : P) : x.val.val∈A := x.val.property
  have pairinj : Function.Injective pair := by
    intro x y eq
    have mem : x.val.val∈pair y := eq ▸ mem_insert_self _ _
    have c : x.val.val=y.val.val ∨ x.val.val=f y := by simpa [pair] using mem
    exact Subtype.ext (Subtype.ext (c.resolve_right (fun e => off y (e ▸ xl x))))
  let Q : Family V := (univ : Finset P).map ⟨pair,pairinj⟩
  have hs : Q⊆edges G := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_map.mp hp
    exact (edge_iff' G _).mpr ⟨x.val.val,f x,adj x,rfl⟩
  have hm : Matching Q := by
    intro p hp q hq pq
    obtain ⟨x,_,rfl⟩ := mem_map.mp hp
    obtain ⟨y,_,rfl⟩ := mem_map.mp hq
    have ne : x≠y := fun e=>pq (congrArg pair e)
    rw [Finset.disjoint_left]
    intro z zp zq
    rcases (show z=x.val.val ∨ z=f x by simpa [pair] using zp) with h|h <;>
      rcases (show z=y.val.val ∨ z=f y by simpa [pair] using zq) with j|j
    · exact ne (Subtype.ext (Subtype.ext (h.symm.trans j)))
    · exact off y ((h.symm.trans j) ▸ xl x)
    · exact off x ((j.symm.trans h) ▸ xl y)
    · exact ne (inj (h.symm.trans j))
  simpa only [Q,card_map,card_univ,Fintype.card_coe] using m.2.2 Q hs hm

/-- Kőnig's cover direction, via Hall's theorem with dummy targets. -/
theorem bipartite_cover_of_maximum {M : Family V} (m : IsMaximum G M)
    (bip : G.IsBipartite) : ∃ C : Finset V,G.IsVertexCover (C:Set V) ∧ C.card≤M.card := by
  classical
  obtain ⟨c,hc⟩ := bip
  let A : Finset V := univ.filter (fun x=>c x=0)
  have orient {x y : V} (h : G.Adj x y) : (x∈A ∧ y∉A) ∨ (y∈A ∧ x∉A) := by
    have ne := hc h
    simp only [A,mem_filter,mem_univ,true_and]
    have vne : (c x).val≠(c y).val := fun e=>ne (Fin.ext e)
    have xb := (c x).isLt
    have yb := (c y).isLt
    have zero (x : V) : c x=0 ↔ (c x).val=0 := by
      constructor
      · intro h; rw [h]; rfl
      · intro h; apply Fin.ext; exact h
    rw [zero x,zero y]
    omega
  by_cases small : A.card≤M.card
  · exact ⟨A,fun _ _ h=>(orient h).elim (fun p=>Or.inl p.1) (fun p=>Or.inr p.1),small⟩
  let t (a : A) := G.neighborFinset a.val
  let d := A.card-M.card-1
  rcases MatchingHall.deficiency_or_partial t d with ⟨S,defect⟩|⟨P,large,f,inj,mem⟩
  · let k : A ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
    let C : Finset V := ((univ : Finset A) \ S).map k ∪ S.biUnion t
    have add_left (x y : V) (xA : x∈A) (adj : G.Adj x y) : x∈C ∨ y∈C := by
      let a : A := ⟨x,xA⟩
      by_cases as : a∈S
      · exact Or.inr (mem_union_right _ (mem_biUnion.mpr ⟨a,as,(G.mem_neighborFinset x y).mpr adj⟩))
      · exact Or.inl (mem_union_left _ (mem_map.mpr ⟨a,mem_sdiff.mpr ⟨mem_univ _,as⟩,rfl⟩))
    have cover : G.IsVertexCover (C:Set V) := by
      intro x y adj
      rcases orient adj with e|e
      · exact add_left x y e.1 adj
      · exact Or.symm (add_left y x e.1 adj.symm)
    have card := card_union_le (((univ : Finset A) \ S).map k) (S.biUnion t)
    have total := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ,Fintype.card_coe] at total
    rw [card_map] at card
    change C.card≤_ at card
    exact ⟨C,cover,by dsimp [d] at defect; omega⟩
  · have adj (x : P) : G.Adj x.val.val (f x) := (G.mem_neighborFinset _ _).mp (mem x)
    have off (x : P) : f x∉A := by
      rcases orient (adj x) with e|e
      · exact e.2
      · exact (e.2 x.val.property).elim
    have max := partial_matching_le G m A P f inj adj off
    rw [Fintype.card_coe] at large
    dsimp [d] at large
    omega

#print axioms bipartite_cover_of_maximum
end MaximumMatchingAugment
