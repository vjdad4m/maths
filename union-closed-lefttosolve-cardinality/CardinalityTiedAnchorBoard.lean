import CardinalityStableBoardTransport

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def privateAnchorModuleGenerators : Finset (Finset (Fin 3)) :=
  ({7} : Finset ℕ).image (decodeSubset 3)
def privateAnchorModuleGates : Finset (Fin 3) := decodeSubset 3 3
def privateAnchorWeights (i : Fin 3) : ℕ := if i.val<2 then 1 else 0
def privateAnchorModuleMoves : Finset ℕ := {0,7}
def privateAnchorModuleBoard : Finset ℕ := {0,1,2,3,7}

private theorem privateAnchor_generated :
    generatedFamily privateAnchorModuleGenerators=privateAnchorModuleMoves.image (decodeSubset 3) := by decide

private theorem privateAnchor_board :
    disjointFamilyProduct privateAnchorModuleGates.powerset (generatedFamily privateAnchorModuleGenerators)=
      privateAnchorModuleBoard.image (decodeSubset 3) := by decide

private theorem privateAnchor_bounds : ∀ a∈privateAnchorModuleBoard,a<2^3 := by decide

private def privateAnchorOrdinaryEdges : Finset (LocalCreditEdge ℕ) := {⟨0,7,2⟩}

private theorem privateAnchorOrdinary_law (J : Finset (Finset (Fin 3)))
    (sub : J⊆privateAnchorModuleBoard.image (decodeSubset 3))
    (stable : ∀ A∈J,∀ b∈privateAnchorModuleMoves,A∪decodeSubset 3 b∈J) :
    0≤∑ A∈J,maskWeightedOrdinary privateAnchorWeights A := by
  apply stable_board_sparse_budget 3 privateAnchorModuleBoard privateAnchorModuleMoves
    (maskWeightedOrdinary privateAnchorWeights) privateAnchor_bounds privateAnchorOrdinaryEdges
  · decide
  · decide
  · decide
  · decide
  · exact sub
  · exact stable

private def privateAnchorWeightedEdges : Finset (LocalCreditEdge ℕ) := {⟨0,7,2⟩,⟨1,7,1⟩,⟨2,7,1⟩}

private theorem privateAnchorWeighted_law (J : Finset (Finset (Fin 3)))
    (sub : J⊆privateAnchorModuleBoard.image (decodeSubset 3))
    (stable : ∀ A∈J,∀ b∈privateAnchorModuleMoves,A∪decodeSubset 3 b∈J) :
    0≤∑ A∈J,maskWeightedIntrinsic privateAnchorWeights A := by
  apply stable_board_sparse_budget 3 privateAnchorModuleBoard privateAnchorModuleMoves
    (maskWeightedIntrinsic privateAnchorWeights) privateAnchor_bounds privateAnchorWeightedEdges
  · decide
  · decide
  · decide
  · decide
  · exact sub
  · exact stable

theorem privateAnchor_tied_board_law (J : Finset (Finset (Fin 3)))
    (sub : J⊆disjointFamilyProduct privateAnchorModuleGates.powerset (generatedFamily privateAnchorModuleGenerators))
    (one : ∀ A∈J,∀ C∈privateAnchorModuleGenerators,A∪C∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic privateAnchorWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary privateAnchorWeights A) := by
  have stable : ∀ A∈J,∀ b∈privateAnchorModuleMoves,A∪decodeSubset 3 b∈J := by
    intro A a b bm
    apply stable_trace_generated J privateAnchorModuleGenerators one A a
    rw [privateAnchor_generated]
    exact mem_image_of_mem _ bm
  rw [privateAnchor_board] at sub
  exact ⟨privateAnchorWeighted_law J sub stable,privateAnchorOrdinary_law J sub stable⟩

#print axioms privateAnchor_tied_board_law
end UnionClosedBoundary
