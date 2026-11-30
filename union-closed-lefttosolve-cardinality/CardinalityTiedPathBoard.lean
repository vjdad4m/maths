import CardinalityStableBoardTransport
import CardinalityPathModule

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 40000
set_option maxHeartbeats 0

def privatePathWeights (_ : Fin 7) : ℕ := 1

private theorem path_closed_board :
    disjointFamilyProduct pathModuleGates.powerset (generatedFamily pathModuleGenerators)=
      pathMaskBoard.image (decodeSubset 7) := by
  rw [←pathMask_gateInputs,pathMask_generated,←decode_mask_product]
  congr 1
  decide

private theorem tied_path_ord_mask (a : ℕ) :
    maskWeightedOrdinary privatePathWeights (decodeSubset 7 a)=pathOrdinaryMaskScore a := by
  have h := sum_signed_hits (univ:Finset (Fin 7)) (decodeSubset 7 a)
  simpa [maskWeightedOrdinary,privatePathWeights,gateImbalance,pathOrdinaryMaskScore] using h

private theorem tied_path_weighted_mask (a : ℕ) :
    maskWeightedIntrinsic privatePathWeights (decodeSubset 7 a)=pathWeightedMaskScore a := by
  have h := memberBlockScore_formula (univ:Finset (Fin 7)) (decodeSubset 7 a)
  simpa [maskWeightedIntrinsic,privatePathWeights,memberBlockScore,pathWeightedMaskScore,
    pathOrdinaryMaskScore] using h

theorem privatePath_tied_board_law (J : Finset (Finset (Fin 7)))
    (sub : J⊆disjointFamilyProduct pathModuleGates.powerset (generatedFamily pathModuleGenerators))
    (one : ∀ A∈J,∀ C∈pathModuleGenerators,A∪C∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic privatePathWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary privatePathWeights A) := by
  have stable : ∀ A∈J,∀ b∈pathModuleMasks,A∪decodeSubset 7 b∈J := by
    intro A a b bm
    apply stable_trace_generated J pathModuleGenerators one A a
    rw [pathMask_generated]
    exact mem_image_of_mem _ bm
  rw [path_closed_board] at sub
  constructor
  · refine stable_board_sparse_budget 7 pathMaskBoard pathModuleMasks
      (maskWeightedIntrinsic privatePathWeights) pathMask_boardBound pathWeightedEdges
      (fun a h => by rw [tied_path_weighted_mask]; exact pathWeighted_row a h)
      (fun a h => by rw [tied_path_weighted_mask]; exact pathWeighted_column a h)
      (by decide) pathWeighted_promotes J sub stable
  · refine stable_board_sparse_budget 7 pathMaskBoard pathModuleMasks
      (maskWeightedOrdinary privatePathWeights) pathMask_boardBound pathOrdinaryEdges
      (fun a h => by rw [tied_path_ord_mask]; exact pathOrdinary_row a h)
      (fun a h => by rw [tied_path_ord_mask]; exact pathOrdinary_column a h)
      (by decide) pathOrdinary_promotes J sub stable

#print axioms privatePath_tied_board_law
end UnionClosedBoundary
