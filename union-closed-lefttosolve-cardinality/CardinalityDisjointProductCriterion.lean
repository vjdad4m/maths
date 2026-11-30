import CardinalityDisjointFamilyProduct

namespace UnionClosedBoundary
open Finset
variable {V : Type*} [DecidableEq V]

/-- Union closure together with closure under taking the two
projections is enough to give an actual product of the restrictions. -/
theorem disjoint_product_of_projections
    (F : Finset (Finset V)) (U W : Finset V)
    (hsub : ∀ A∈F,A⊆U∪W)
    (closed : ∀ A∈F,∀ B∈F,A∪B∈F)
    (projU : ∀ A∈F,A∩U∈F) (projW : ∀ A∈F,A∩W∈F) :
    F=disjointFamilyProduct (F.filter (fun A => A⊆U)) (F.filter (fun A => A⊆W)) := by
  classical
  ext A
  constructor
  · intro aF
    refine mem_image.mpr ⟨(A∩U,A∩W),mem_product.mpr ⟨?_,?_⟩,?_⟩
    · exact mem_filter.mpr ⟨projU A aF,inter_subset_right⟩
    · exact mem_filter.mpr ⟨projW A aF,inter_subset_right⟩
    change (A∩U)∪(A∩W)=A
    ext x
    constructor
    · intro h
      exact (mem_union.mp h).elim (fun u => (mem_inter.mp u).1) (fun w => (mem_inter.mp w).1)
    · intro xA
      rcases mem_union.mp (hsub A aF xA) with xU|xW
      · exact mem_union_left _ (mem_inter.mpr ⟨xA,xU⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨xA,xW⟩)
  · intro h
    obtain ⟨B,b,e⟩ := mem_image.mp h
    obtain ⟨l,r⟩ := mem_product.mp b
    exact e ▸ closed _ (mem_filter.mp l).1 _ (mem_filter.mp r).1

#print axioms disjoint_product_of_projections
end UnionClosedBoundary
