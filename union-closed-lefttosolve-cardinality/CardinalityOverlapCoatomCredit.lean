import CardinalityOverlapFiber
import CardinalityBlockFiberCredit
import Mathlib.Algebra.BigOperators.Fin

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]
set_option maxHeartbeats 6500000

/-- Two triples sharing just one point supply a five-point anchor. If
all five corresponding coatoms are present, only proper disjoint members
can pay for a negative total score on that anchor. -/
theorem score_overlap_add_proper_disjoint_credit
    (F : Finset (Finset V)) (U : Finset V) (p : Fin 5 ↪ V)
    (sub : (univ : Finset (Fin 5)).map p⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (erased : ∀ i, U.erase (p i)∈F) :
    0≤(∑ i : Fin 5,score F (p i))+
      ∑ A∈F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p)),
        if A=U\((univ:Finset (Fin 5)).map p) then 0 else 4*(A.card:ℤ) := by
  classical
  let K := (univ : Finset (Fin 5)).map p
  let blocks : Fin 5 → Finset V := fun i => {p i}
  have lift (Q : Finset (Fin 5)) : Q.biUnion blocks=Q.map p := by
    ext w
    simp [blocks,mem_biUnion,eq_comm]
  have cover : overlapLeft∪overlapRight=(univ:Finset (Fin 5)) := by decide
  have top : (univ.biUnion blocks)∈F := by
    rw [lift,←cover,map_union]
    exact hu _ left _ right
  have good := sum_score_blocks_add_disjoint_credit_with_traces F blocks p
    (fun i => by simp [blocks])
    (by
      intro i j ne
      exact Finset.disjoint_singleton.mpr (fun e => ne (p.injective e)))
    (by
      intro A _ i w wm
      obtain rfl : w=p i := mem_singleton.mp wm
      rfl)
    top hu (fun A => if A=U\K then 0 else 4*(A.card:ℤ)) ?_
  · simpa [lift,K] using good
  intro R H _ t cl _ decode
  have stable (Q : Finset (Fin 5)) (q : Q∈H) :
      Q∪overlapLeft∈H ∧ Q∪overlapRight∈H := by
    have inF := (decode Q).mp q
    constructor
    · apply (decode _).mpr
      rw [lift,map_union,←union_assoc,←lift]
      exact hu _ inF _ left
    · apply (decode _).mpr
      rw [lift,map_union,←union_assoc,←lift]
      exact hu _ inF _ right
  by_cases large : R=U\K
  · have localCoatom (Q : Finset (Fin 5)) (c : Q.card=4) : Q∈H := by
      have miss : ∃ i : Fin 5, i∉Q := by
        by_contra! h
        have e : Q=univ := eq_univ_of_forall h
        simp [e] at c
      obtain ⟨i,hi⟩ := miss
      have le : Q⊆univ.erase i := by
        intro j jQ
        exact mem_erase.mpr ⟨fun ji => hi (ji ▸ jQ),mem_univ _⟩
      have eq : Q=univ.erase i := eq_of_subset_of_card_le le (by simp [c])
      apply (decode _).mpr
      rw [lift,eq,large]
      have identities : (U\K)∪(univ.erase i).map p=U.erase (p i) := by
        ext w
        simp only [mem_union,mem_sdiff,mem_map,mem_erase,mem_univ,true_and,K]
        constructor
        · rintro (⟨wU,notK⟩|⟨j,jne,rfl⟩)
          · exact ⟨fun e => notK ⟨i,e.symm⟩,wU⟩
          · exact ⟨fun e => jne.1 (p.injective e),sub (mem_map.mpr ⟨j,mem_univ _,rfl⟩)⟩
        · rintro ⟨ne,wU⟩
          by_cases k : ∃ a : Fin 5, p a=w
          · obtain ⟨j,rfl⟩ := k
            exact Or.inr ⟨j,⟨fun e => ne (congrArg p e),trivial⟩,rfl⟩
          · exact Or.inl ⟨wU,k⟩
      rw [identities]
      exact erased i
    simpa [large,blocks] using overlap_fiber_coatoms R.card H t cl stable localCoatom
  · simpa [large,blocks] using overlap_fiber_disjoint_credit R.card H t cl stable

/-- If two one-point-overlapping triples have their five coatom
extensions, families without proper disjoint nonempty members have a
witness on those five points. -/
theorem cardinalityWeighted_overlap_two_triples
    (F : Finset (Finset V)) (U : Finset V) (p : Fin 5 ↪ V)
    (sub : (univ : Finset (Fin 5)).map p⊆U)
    (left : overlapLeft.map p∈F) (right : overlapRight.map p∈F)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F) (erased : ∀ i, U.erase (p i)∈F)
    (hit : ∀ A∈F, Disjoint A ((univ:Finset (Fin 5)).map p) →
      A=U\((univ:Finset (Fin 5)).map p) ∨ A=∅) :
    ∃ i : Fin 5, (∑ A∈F.filter (fun A => p i∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => p i∈A), A.card := by
  classical
  have h := score_overlap_add_proper_disjoint_credit F U p sub left right hu erased
  have credit : (∑ A∈F.filter (fun A => Disjoint A ((univ:Finset (Fin 5)).map p)),
        if A=U\((univ:Finset (Fin 5)).map p) then 0 else 4*(A.card:ℤ))=0 := by
    apply sum_eq_zero
    intro A ha
    obtain ⟨aF,aD⟩ := mem_filter.mp ha
    rcases hit A aF aD with e|e
    · simp [e]
    · simp [e]
  rw [credit,add_zero] at h
  by_contra! none
  have neg (i : Fin 5) : score F (p i)<0 := lt_of_not_ge (fun ge =>
    (not_le_of_gt (none i)) ((score_nonneg_iff F (p i)).mp ge))
  exact (not_lt_of_ge h) (sum_neg (fun i _ => neg i) ⟨0,mem_univ _⟩)

#print axioms score_overlap_add_proper_disjoint_credit
#print axioms cardinalityWeighted_overlap_two_triples
end UnionClosedBoundary
