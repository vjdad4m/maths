import CardinalityWeightedModuleTrace
import CardinalityTriangleModuleKernel
import CardinalityVaughanLinearTriangleOrdinary
import CardinalityVaughanLinearTriangleWeighted
import CardinalityVaughanCoatomFiveOrdinary
import CardinalityVaughanCoatomFiveWeighted

namespace UnionClosedBoundary
open Finset

set_option maxRecDepth 30000 in
private theorem vaughanLinearTriangle_law
    (J : Finset (Finset (Fin 6))) (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈vaughanLinearTriangleSeeds,A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanLinearTriangleWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanLinearTriangleWeights A) := by
  have stable : ∀ A∈J,∀ b∈vaughanLinearTriangleMoves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanLinearTriangleSeeds one A a
    rw [vaughanLinearTriangle_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanLinearTriangleMoves (maskWeightedIntrinsic vaughanLinearTriangleWeights)
      vaughanLinearTriangle_moves_bound vaughanLinearTriangleWeighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanLinearTriangleMoves (maskWeightedOrdinary vaughanLinearTriangleWeights)
      vaughanLinearTriangle_moves_bound vaughanLinearTriangleOrdinary_mask_law J cl stable⟩

set_option maxRecDepth 30000 in
private theorem vaughanCoatomFive_law
    (J : Finset (Finset (Fin 5))) (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈vaughanCoatomFiveSeeds,A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanCoatomFiveWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanCoatomFiveWeights A) := by
  have stable : ∀ A∈J,∀ b∈vaughanCoatomFiveMoves,A∪decodeSubset 5 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanCoatomFiveSeeds one A a
    rw [vaughanCoatomFive_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 5 vaughanCoatomFiveMoves (maskWeightedIntrinsic vaughanCoatomFiveWeights)
      vaughanCoatomFive_moves_bound vaughanCoatomFiveWeighted_mask_law J cl stable,
    stable_local_mask_lift 5 vaughanCoatomFiveMoves (maskWeightedOrdinary vaughanCoatomFiveWeights)
      vaughanCoatomFive_moves_bound vaughanCoatomFiveOrdinary_mask_law J cl stable⟩


variable {V : Type*} [DecidableEq V]

/-- A linear triangle of three triple members forces a weighted
witness on the six local points, even if other members use all
of those points freely. -/
theorem cardinalityWeighted_linear_triangle_members
    (F : Finset (Finset V)) (e : Fin 6↪V)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (triples : ∀ A∈triangleModuleGenerators,A.map e∈F) :
    ∃ z∈((univ:Finset (Fin 6)).map e),0≤score F z := by
  have forms : vaughanLinearTriangleSeeds=triangleModuleGenerators := by decide
  apply weighted_witness_from_forced_local_sets F e vaughanLinearTriangleSeeds
    vaughanLinearTriangleWeights 0 (by decide) cl _ vaughanLinearTriangle_law
  simpa only [forms] using triples

/-- A five-point set whose five four-element deletions are all
members forces a weighted witness, at arbitrary ambient order. -/
theorem cardinalityWeighted_five_point_all_coatoms
    (F : Finset (Finset V)) (T : Finset V) (five : T.card=5)
    (cl : ∀ A∈F,∀ B∈F,A∪B∈F)
    (coatoms : ∀ x∈T,T.erase x∈F) :
    ∃ z∈T,0≤score F z := by
  classical
  let f : Fin 5 ≃ ↥T := Fintype.equivOfCardEq (by simpa using five.symm)
  let e : Fin 5↪V := ⟨fun i => (f i).val,fun i j he => f.injective (Subtype.ext he)⟩
  have top : ((univ:Finset (Fin 5)).map e)=T := by
    ext x
    constructor
    · intro m
      obtain ⟨i,_,rfl⟩ := mem_map.mp m
      exact (f i).property
    · intro xT
      let i := f.symm ⟨x,xT⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val (f.apply_symm_apply ⟨x,xT⟩)⟩
  have shapes : vaughanCoatomFiveSeeds=(univ:Finset (Fin 5)).image
      (fun i => (univ:Finset (Fin 5)).erase i) := by decide
  have inputs : ∀ A∈vaughanCoatomFiveSeeds,A.map e∈F := by
    intro A h
    rw [shapes] at h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [map_erase,top]
    exact coatoms _ ((f i).property)
  rw [←top]
  exact weighted_witness_from_forced_local_sets F e vaughanCoatomFiveSeeds
    vaughanCoatomFiveWeights 0 (by decide) cl inputs vaughanCoatomFive_law

#print axioms cardinalityWeighted_linear_triangle_members
#print axioms cardinalityWeighted_five_point_all_coatoms
end UnionClosedBoundary
