import CardinalityBlockFiberThree
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- An anchor consisting of a tied block and two other points suffices
when the block has at least three elements and the ground set has
at most three times the block size plus three elements. -/
theorem cardinalityWeighted_tied_block_with_two
    (F : Finset (Finset V)) (U C : Finset V) (x y z : V)
    (xC : x∈C) (cy : y∉C) (cz : z∉C) (yz : y≠z)
    (c3 : 3≤C.card) (ambient : U.card≤3*C.card+3)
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
  have csub : C∪{y,z}⊆U := subU _ anchor
  have keyCard : (C∪{y,z}).card=C.card+2 := by
    have disj : Disjoint C ({y,z}:Finset V) := Finset.disjoint_left.mpr (by
      intro v vC vK
      simp only [mem_insert,mem_singleton] at vK
      rcases vK with rfl|rfl
      · exact cy vC
      · exact cz vC)
    rw [card_union_of_disjoint disj,card_insert_of_notMem (by simpa using yz),card_singleton]
  refine cardinalityWeighted_block_fibers (by decide : 0<3) F U blocks reps ?_ ?_ ?_
    (key.symm ▸ anchor) subU hu (2*C.card+1) ?_ ?_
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
    have total : (∑ j : Fin 3, ((blocks j).card:ℤ)) = (C.card:ℤ)+2 := by
      simp [blocks,Fin.sum_univ_three]
      omega
    apply blockFiber_three_bound _ (fun i => card_pos.mpr ⟨reps i,by
      fin_cases i <;> simp [reps,blocks,xC]⟩) r H all closed
    · intro i
      rw [total]
      fin_cases i <;> simp [blocks] <;> omega
    · rw [total]
      omega

#print axioms cardinalityWeighted_tied_block_with_two
end UnionClosedBoundary
