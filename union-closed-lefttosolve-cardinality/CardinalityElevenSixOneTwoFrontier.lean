import CardinalityElevenSixCompleteOutsideLarge
import CardinalityElevenSixTriple

namespace UnionClosedBoundary.FiniteMask
open Finset
variable {V : Type*} [DecidableEq V]

def sixNegativeOptional {F : Finset (Finset V)} {U : Finset V}
    (E : OmissionShapeEncoding 11 F U) : Finset (Fin 5) :=
  univ.filter (fun i =>
    (∑ a∈(F.image E.f).filter (fun q => q.testBit 5=true),singletonMaskScore (sixLargeSlot i) a)<0)

/-- The only outstanding eleven-point families with six ten-element
members are in the single large shape and have one or two negative
optional upper scores. -/
theorem cardinalityWeighted_eleven_six_reduce_to_one_two
    (F : Finset (Finset V)) (U : Finset V)
    (htop : U∈F) (hU : U.card=11) (hsub : ∀ A∈F,A⊆U)
    (hu : ∀ A∈F,∀ B∈F,A∪B∈F)
    (six : (F.filter (fun A => A.card=10)).card=6)
    (small : ∀ J : Finset (Finset V), (∃ A∈J,A.Nonempty) →
      (∀ A∈J,∀ B∈J,A∪B∈J) → (J.biUnion id).card≤10 →
      ∃ x : V, (∑ A∈J.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈J.filter (fun A => x∈A), A.card)
    (residual : ∀ E : OmissionShapeEncoding 11 F U, E.shape=sixLargeShape →
      (∀ A∈F,A.Nonempty → 3≤A.card) →
      (sixNegativeOptional E).card=1 ∨ (sixNegativeOptional E).card=2 →
      ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
        ∑ A∈F.filter (fun A => x∈A), A.card) :
    ∃ x : V, (∑ A∈F.filter (fun A => x∉A), (A.card+1))≤
      ∑ A∈F.filter (fun A => x∈A), A.card := by
  apply cardinalityWeighted_eleven_six_reduce_to_large F U htop hU hsub hu six
  intro E sh hmin
  by_cases empty : (sixNegativeOptional E).card=0
  · refine cardinalityWeighted_eleven_six_large_safe_given_ten E htop hU hsub hu sh ?_ small
    intro i
    by_contra! q
    have m : i∈sixNegativeOptional E := mem_filter.mpr ⟨mem_univ _,q⟩
    have z := card_pos.mpr ⟨i,m⟩
    omega
  by_cases few : (sixNegativeOptional E).card≤2
  · exact residual E sh hmin (by omega)
  have tall : 3≤(sixNegativeOptional E).card := by omega
  obtain ⟨B,sub,num⟩ := exists_subset_card_eq tall
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp num
  have na := (mem_filter.mp (sub (eq.symm ▸ (by simp : a∈({a,b,c} : Finset (Fin 5)))))).2
  have nb := (mem_filter.mp (sub (eq.symm ▸ (by simp : b∈({a,b,c} : Finset (Fin 5)))))).2
  have nc := (mem_filter.mp (sub (eq.symm ▸ (by simp : c∈({a,b,c} : Finset (Fin 5)))))).2
  exact cardinalityWeighted_eleven_six_large_triple_negative E htop hU hsub hu hmin sh
    a b c ab ac bc na nb nc small

#print axioms cardinalityWeighted_eleven_six_reduce_to_one_two
end UnionClosedBoundary.FiniteMask
