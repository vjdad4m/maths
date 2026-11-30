import CardinalityBlockFiber
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxRecDepth 40000
set_option maxHeartbeats 17000000

private def sizes311 (i : Fin 3) : ℕ := if i=0 then 3 else 1

/-- Three blocks of sizes 3, 1, 1. The six outside places allowed in
an eleven-point family still leave at least one unit of total credit
in a union-closed fiber containing all three blocks. -/
private theorem checked311 :
    ∀ r : Fin 7, ∀ H ∈ (univ : Finset (Fin 3)).powerset.powerset,
      (univ : Finset (Fin 3))∈H →
      (∀ A∈H,∀ B∈H,A∪B∈H) →
      (1:ℤ)≤∑ Q∈H, blockFiberWeight sizes311 r.val Q := by
  decide +kernel

/-- An anchor consisting of a tied three-point block and two other
points suffices for the eleven-point cardinality-weighted inequality.
All members containing one point of the three-block must contain all
three, but the other two points can occur independently. -/
theorem cardinalityWeighted_tied_triple_with_two
    (F : Finset (Finset V)) (U C : Finset V) (x y z : V)
    (xC : x∈C) (cy : y∉C) (cz : z∉C) (yz : y≠z)
    (c3 : C.card=3) (u11 : U.card≤11)
    (anchor : C∪{y,z}∈F)
    (tied : ∀ A∈F,∀ w∈C,w∈A ↔ x∈A)
    (subU : ∀ A∈F,A⊆U) (hu : ∀ A∈F,∀ B∈F,A∪B∈F) :
    ∃ w : V, (∑ A∈F.filter (fun A => w∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => w∈A), A.card := by
  classical
  let blocks : Fin 3 → Finset V := fun i => if i=0 then C else if i=1 then {y} else {z}
  let reps : Fin 3 → V := fun i => if i=0 then x else if i=1 then y else z
  have key : (univ.biUnion blocks)=C∪{y,z} := by
    ext w
    constructor
    · intro m
      obtain ⟨i,_,v⟩ := mem_biUnion.mp m
      fin_cases i <;> simp_all [blocks]
    · intro m
      rcases mem_union.mp m with m|m
      · exact mem_biUnion.mpr ⟨0,mem_univ _,m⟩
      · rcases mem_insert.mp m with rfl|m
        · exact mem_biUnion.mpr ⟨1,mem_univ _,by simp [blocks]⟩
        · exact mem_biUnion.mpr ⟨2,mem_univ _,m⟩
  have s : (fun i => (blocks i).card)=sizes311 := by
    funext i
    fin_cases i <;> simp [blocks,sizes311,c3]
  have csub : C∪{y,z}⊆U := subU _ anchor
  have keyCard : (C∪{y,z}).card=5 := by
    have disj : Disjoint C ({y,z}:Finset V) := Finset.disjoint_left.mpr (by
      intro v vC vK
      simp only [mem_insert,mem_singleton] at vK
      rcases vK with rfl|rfl
      · exact cy vC
      · exact cz vC)
    rw [card_union_of_disjoint disj,c3,card_insert_of_notMem (by simpa using yz),card_singleton]
  refine cardinalityWeighted_block_fibers (by decide : 0<3) F U blocks reps ?_ ?_ ?_
    (key.symm ▸ anchor) subU hu 6 ?_ ?_
  · intro i
    fin_cases i <;> simp [blocks,reps,xC]
  · intro i j ne
    fin_cases i <;> fin_cases j <;> simp_all [blocks,Finset.disjoint_singleton_left,Finset.disjoint_singleton_right,yz.symm]
  · intro A aF i w wm
    fin_cases i
    · exact tied A aF w wm
    · have e : w=y := mem_singleton.mp wm
      subst w
      rfl
    · have e : w=z := mem_singleton.mp wm
      subst w
      rfl
  · rw [key,card_sdiff_of_subset csub,keyCard]
    omega
  · intro r r6 H all closed
    rw [s]
    exact (by
      have h : H∈(univ : Finset (Fin 3)).powerset.powerset := by
        apply mem_powerset.mpr
        intro A _
        exact mem_powerset.mpr (subset_univ _)
      exact (show (0:ℤ)≤1 by decide).trans (checked311 ⟨r,by omega⟩ H h all closed))

#print axioms cardinalityWeighted_tied_triple_with_two
end UnionClosedBoundary
