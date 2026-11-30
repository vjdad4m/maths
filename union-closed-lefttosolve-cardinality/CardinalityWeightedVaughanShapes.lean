import CardinalityWeightedModuleTrace
import CardinalityThreeCommonShapes
import CardinalityVaughanTriangleOrdinary
import CardinalityVaughanTriangleWeighted
import CardinalityVaughanChainOrdinary
import CardinalityVaughanChainWeighted
import CardinalityVaughanStarOrdinary
import CardinalityVaughanStarWeighted
import CardinalityVaughanForkOrdinary
import CardinalityVaughanForkWeighted
import CardinalityVaughanSunflowerOrdinary
import CardinalityVaughanSunflowerWeighted

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 30000 in
private theorem vaughanTriangle_local_law
    (J : Finset (Finset (Fin 4))) (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈vaughanTriangleSeeds,A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanTriangleWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanTriangleWeights A) := by
  have stable : ∀ A∈J,∀ b∈vaughanTriangleMoves,A∪decodeSubset 4 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanTriangleSeeds one A a
    rw [vaughanTriangle_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 4 vaughanTriangleMoves (maskWeightedIntrinsic vaughanTriangleWeights)
      vaughanTriangle_moves_bound vaughanTriangleWeighted_mask_law J cl stable,
    stable_local_mask_lift 4 vaughanTriangleMoves (maskWeightedOrdinary vaughanTriangleWeights)
      vaughanTriangle_moves_bound vaughanTriangleOrdinary_mask_law J cl stable⟩

set_option maxRecDepth 30000 in
private theorem vaughanChain_local_law
    (J : Finset (Finset (Fin 5))) (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈vaughanChainSeeds,A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanChainWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanChainWeights A) := by
  have stable : ∀ A∈J,∀ b∈vaughanChainMoves,A∪decodeSubset 5 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanChainSeeds one A a
    rw [vaughanChain_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 5 vaughanChainMoves (maskWeightedIntrinsic vaughanChainWeights)
      vaughanChain_moves_bound vaughanChainWeighted_mask_law J cl stable,
    stable_local_mask_lift 5 vaughanChainMoves (maskWeightedOrdinary vaughanChainWeights)
      vaughanChain_moves_bound vaughanChainOrdinary_mask_law J cl stable⟩

set_option maxRecDepth 30000 in
private theorem vaughanStar_local_law
    (J : Finset (Finset (Fin 5))) (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈vaughanStarSeeds,A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanStarWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanStarWeights A) := by
  have stable : ∀ A∈J,∀ b∈vaughanStarMoves,A∪decodeSubset 5 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanStarSeeds one A a
    rw [vaughanStar_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 5 vaughanStarMoves (maskWeightedIntrinsic vaughanStarWeights)
      vaughanStar_moves_bound vaughanStarWeighted_mask_law J cl stable,
    stable_local_mask_lift 5 vaughanStarMoves (maskWeightedOrdinary vaughanStarWeights)
      vaughanStar_moves_bound vaughanStarOrdinary_mask_law J cl stable⟩

set_option maxRecDepth 30000 in
private theorem vaughanFork_local_law
    (J : Finset (Finset (Fin 6))) (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈vaughanForkSeeds,A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanForkWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanForkWeights A) := by
  have stable : ∀ A∈J,∀ b∈vaughanForkMoves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanForkSeeds one A a
    rw [vaughanFork_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 6 vaughanForkMoves (maskWeightedIntrinsic vaughanForkWeights)
      vaughanFork_moves_bound vaughanForkWeighted_mask_law J cl stable,
    stable_local_mask_lift 6 vaughanForkMoves (maskWeightedOrdinary vaughanForkWeights)
      vaughanFork_moves_bound vaughanForkOrdinary_mask_law J cl stable⟩

set_option maxRecDepth 30000 in
private theorem vaughanSunflower_local_law
    (J : Finset (Finset (Fin 7))) (cl : ∀ A∈J,∀ B∈J,A∪B∈J)
    (one : ∀ A∈J,∀ B∈vaughanSunflowerSeeds,A∪B∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic vaughanSunflowerWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary vaughanSunflowerWeights A) := by
  have stable : ∀ A∈J,∀ b∈vaughanSunflowerMoves,A∪decodeSubset 7 b∈J := by
    intro A a b bm
    apply stable_trace_generated J vaughanSunflowerSeeds one A a
    rw [vaughanSunflower_moves_generated]
    exact mem_image_of_mem _ bm
  exact ⟨stable_local_mask_lift 7 vaughanSunflowerMoves (maskWeightedIntrinsic vaughanSunflowerWeights)
      vaughanSunflower_moves_bound vaughanSunflowerWeighted_mask_law J cl stable,
    stable_local_mask_lift 7 vaughanSunflowerMoves (maskWeightedOrdinary vaughanSunflowerWeights)
      vaughanSunflower_moves_bound vaughanSunflowerOrdinary_mask_law J cl stable⟩


set_option maxRecDepth 30000 in
/-- The five common-point shapes give weighted local laws with
no privacy assumption. The fiber can contain any of its points. -/
theorem vaughan_weighted_common_shape_law (m : Fin 5) (p : Fin 6) :
    ∃ u : Fin (commonShapeOrder m)→ℕ,∃ i₀ : Fin (commonShapeOrder m),0<u i₀ ∧
      ∀ J : Finset (Finset (Fin (commonShapeOrder m))),
        (∀ A∈J,∀ B∈J,A∪B∈J) →
        (∀ A∈J,∀ B∈(univ:Finset (Fin 3)).image (commonShapeRoots m p),A∪B∈J) →
        (0≤∑ A∈J,maskWeightedIntrinsic u A) ∧
        (0≤∑ A∈J,maskWeightedOrdinary u A) := by
  fin_cases m
  · refine ⟨vaughanTriangleWeights,(0:Fin 4),by decide,?_⟩
    intro J cl one
    have eq : (univ:Finset (Fin 3)).image (commonShapeRoots 0 p)=vaughanTriangleSeeds := by
      rw [common_shape_ordered_image]
      change ((univ:Finset (Fin 3)).image (fun i => decodeSubset 4 (commonShapeMask 0 i))) =
        vaughanTriangleSeeds
      decide
    have stable : ∀ A∈J,∀ B∈vaughanTriangleSeeds,A∪B∈J := by
      rw [←eq]
      exact one
    exact vaughanTriangle_local_law J cl stable
  · refine ⟨vaughanChainWeights,(0:Fin 5),by decide,?_⟩
    intro J cl one
    have eq : (univ:Finset (Fin 3)).image (commonShapeRoots 1 p)=vaughanChainSeeds := by
      rw [common_shape_ordered_image]
      change ((univ:Finset (Fin 3)).image (fun i => decodeSubset 5 (commonShapeMask 1 i))) =
        vaughanChainSeeds
      decide
    have stable : ∀ A∈J,∀ B∈vaughanChainSeeds,A∪B∈J := by
      rw [←eq]
      exact one
    exact vaughanChain_local_law J cl stable
  · refine ⟨vaughanStarWeights,(0:Fin 5),by decide,?_⟩
    intro J cl one
    have eq : (univ:Finset (Fin 3)).image (commonShapeRoots 2 p)=vaughanStarSeeds := by
      rw [common_shape_ordered_image]
      change ((univ:Finset (Fin 3)).image (fun i => decodeSubset 5 (commonShapeMask 2 i))) =
        vaughanStarSeeds
      decide
    have stable : ∀ A∈J,∀ B∈vaughanStarSeeds,A∪B∈J := by
      rw [←eq]
      exact one
    exact vaughanStar_local_law J cl stable
  · refine ⟨vaughanForkWeights,(0:Fin 6),by decide,?_⟩
    intro J cl one
    have eq : (univ:Finset (Fin 3)).image (commonShapeRoots 3 p)=vaughanForkSeeds := by
      rw [common_shape_ordered_image]
      change ((univ:Finset (Fin 3)).image (fun i => decodeSubset 6 (commonShapeMask 3 i))) =
        vaughanForkSeeds
      decide
    have stable : ∀ A∈J,∀ B∈vaughanForkSeeds,A∪B∈J := by
      rw [←eq]
      exact one
    exact vaughanFork_local_law J cl stable
  · refine ⟨vaughanSunflowerWeights,(0:Fin 7),by decide,?_⟩
    intro J cl one
    have eq : (univ:Finset (Fin 3)).image (commonShapeRoots 4 p)=vaughanSunflowerSeeds := by
      rw [common_shape_ordered_image]
      change ((univ:Finset (Fin 3)).image (fun i => decodeSubset 7 (commonShapeMask 4 i))) =
        vaughanSunflowerSeeds
      decide
    have stable : ∀ A∈J,∀ B∈vaughanSunflowerSeeds,A∪B∈J := by
      rw [←eq]
      exact one
    exact vaughanSunflower_local_law J cl stable

#print axioms vaughan_weighted_common_shape_law
end UnionClosedBoundary
