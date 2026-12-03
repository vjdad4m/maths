import ThreeArmMatching
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace MaximumMatchingAugment
open SimpleGraph Finset MatchingTotal

theorem PathArm.prefix_walk {V : Type*} {G : SimpleGraph V} {root : V} {n : ℕ}
    (A : PathArm G root n) (i : Fin (n+1)) :
    ∃ w : G.Walk root (A.vertex i), w.length=i.val := by
  induction e : i.val using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases h : i.val=0
    · have eq : i=0 := Fin.ext h
      subst i
      rw [A.initial]
      exact ⟨.nil,by simpa using e⟩
    · let j : Fin (n+1) := ⟨i.val-1,by have := i.isLt; omega⟩
      have jlt : j.val<k := by dsimp [j]; omega
      obtain ⟨p,hp⟩ := ih j.val jlt j rfl
      have suc : j.val+1=i.val := by dsimp [j]; omega
      refine ⟨p.concat (A.step _ _ suc),?_⟩
      simpa only [Walk.length_concat,hp] using (suc.trans e)

def PathArm.tip {V : Type*} {G : SimpleGraph V} {root : V} {n : ℕ}
    (A : PathArm G root n) : V := A.vertex (Fin.last n)

private theorem arm_tip_dist {V : Type*} {G : SimpleGraph V} {root : V} {n k : ℕ}
    (A : PathArm G root n) (B : PathArm G root k) : G.dist A.tip B.tip≤n+k := by
  obtain ⟨p,hp⟩ := A.prefix_walk (Fin.last n)
  obtain ⟨q,hq⟩ := B.prefix_walk (Fin.last k)
  have D := G.dist_le (p.reverse.append q)
  simpa only [PathArm.tip,Walk.length_append,Walk.length_reverse,hp,hq,Fin.val_last] using D

/-- An edge outside the three arms supplies two units of strict slack in
the triameter versus four times the matching size bound for their tips. -/
theorem tips_distance_four_matching_of_external_edge
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Family V} (m : IsMaximum G M) {root : V} {a b c : ℕ}
    (A : PathArm G root a) (B : PathArm G root b) (C : PathArm G root c)
    (ab : Disjoint A.tailSet B.tailSet) (ac : Disjoint A.tailSet C.tailSet)
    (bc : Disjoint B.tailSet C.tailSet) {x y : V} (xy : G.Adj x y)
    (hx : ¬(x=root ∨ x∈A.tailSet ∨ x∈B.tailSet ∨ x∈C.tailSet))
    (hy : ¬(y=root ∨ y∈A.tailSet ∨ y∈B.tailSet ∨ y∈C.tailSet)) :
    G.dist A.tip B.tip+G.dist A.tip C.tip+G.dist B.tip C.tip+2≤4*M.card := by
  obtain ⟨N,hn,hm,hsize,U⟩ := pack_three_arms G A B C ab ac bc
  let p : Finset V := {x,y}
  have e : p∈edges G := (edge_iff' G _).mpr ⟨x,y,xy,rfl⟩
  have dj (q : Finset V) (hq : q∈N) : Disjoint p q := by
    refine disjoint_left.mpr fun w wp wq=>?_
    rcases (show w=x ∨ w=y by simpa [p] using wp) with rfl|rfl
    · exact hx (U _ (mem_used.mpr ⟨_,hq,wq⟩))
    · exact hy (U _ (mem_used.mpr ⟨_,hq,wq⟩))
  have np : p∉N := fun h=>disjoint_left.mp (dj _ h)
    (by simp [p] : x∈p) (by simp [p] : x∈p)
  have more := m.2.2 _ (insert_subset e hn) (add_matching hm dj)
  rw [card_insert_of_notMem np] at more
  have u := arm_tip_dist A B
  have v := arm_tip_dist A C
  have w := arm_tip_dist B C
  omega

#print axioms tips_distance_four_matching_of_external_edge
end MaximumMatchingAugment
