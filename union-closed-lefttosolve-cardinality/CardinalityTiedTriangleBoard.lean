import CardinalityStableBoardTransport

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def privateTriangleModuleGenerators : Finset (Finset (Fin 6)) :=
  ({41,26,52} : Finset ℕ).image (decodeSubset 6)
def privateTriangleModuleGates : Finset (Fin 6) := decodeSubset 6 7
def privateTriangleWeights (i : Fin 6) : ℕ := if 3≤i.val then 1 else 0
def privateTriangleModuleMoves : Finset ℕ := {0,26,41,52,59,61,62,63}
def privateTriangleModuleBoard : Finset ℕ := {0,1,2,3,4,5,6,7,26,27,30,31,41,43,45,47,52,53,54,55,59,61,62,63}

private theorem privateTriangle_generated :
    generatedFamily privateTriangleModuleGenerators=privateTriangleModuleMoves.image (decodeSubset 6) := by decide

private theorem privateTriangle_board :
    disjointFamilyProduct privateTriangleModuleGates.powerset (generatedFamily privateTriangleModuleGenerators)=
      privateTriangleModuleBoard.image (decodeSubset 6) := by decide

private theorem privateTriangle_bounds : ∀ a∈privateTriangleModuleBoard,a<2^6 := by decide

private def privateTriangleOrdinaryEdges : Finset (LocalCreditEdge ℕ) := {⟨0,26,1⟩,⟨0,41,1⟩,⟨0,52,1⟩,⟨1,27,1⟩,⟨1,53,1⟩,⟨1,59,1⟩,⟨2,43,1⟩,⟨2,54,1⟩,⟨2,59,1⟩,⟨3,55,1⟩,⟨3,59,1⟩,⟨3,63,1⟩,⟨4,30,1⟩,⟨4,45,1⟩,⟨4,61,1⟩,⟨5,31,1⟩,⟨5,61,2⟩,⟨6,62,3⟩,⟨7,47,1⟩,⟨7,63,2⟩}

private theorem privateTriangleOrdinary_law (J : Finset (Finset (Fin 6)))
    (sub : J⊆privateTriangleModuleBoard.image (decodeSubset 6))
    (stable : ∀ A∈J,∀ b∈privateTriangleModuleMoves,A∪decodeSubset 6 b∈J) :
    0≤∑ A∈J,maskWeightedOrdinary privateTriangleWeights A := by
  apply stable_board_sparse_budget 6 privateTriangleModuleBoard privateTriangleModuleMoves
    (maskWeightedOrdinary privateTriangleWeights) privateTriangle_bounds privateTriangleOrdinaryEdges
  · decide
  · decide
  · decide
  · decide
  · exact sub
  · exact stable

private def privateTriangleWeightedEdges : Finset (LocalCreditEdge ℕ) := {⟨0,26,2⟩,⟨0,41,1⟩,⟨1,27,3⟩,⟨1,41,1⟩,⟨1,53,2⟩,⟨2,43,3⟩,⟨2,54,3⟩,⟨3,55,4⟩,⟨3,59,5⟩,⟨4,30,3⟩,⟨4,45,3⟩,⟨5,31,4⟩,⟨5,53,1⟩,⟨5,61,4⟩,⟨6,47,4⟩,⟨6,62,5⟩,⟨7,63,12⟩}

private theorem privateTriangleWeighted_law (J : Finset (Finset (Fin 6)))
    (sub : J⊆privateTriangleModuleBoard.image (decodeSubset 6))
    (stable : ∀ A∈J,∀ b∈privateTriangleModuleMoves,A∪decodeSubset 6 b∈J) :
    0≤∑ A∈J,maskWeightedIntrinsic privateTriangleWeights A := by
  apply stable_board_sparse_budget 6 privateTriangleModuleBoard privateTriangleModuleMoves
    (maskWeightedIntrinsic privateTriangleWeights) privateTriangle_bounds privateTriangleWeightedEdges
  · decide
  · decide
  · decide
  · decide
  · exact sub
  · exact stable

theorem privateTriangle_tied_board_law (J : Finset (Finset (Fin 6)))
    (sub : J⊆disjointFamilyProduct privateTriangleModuleGates.powerset (generatedFamily privateTriangleModuleGenerators))
    (one : ∀ A∈J,∀ C∈privateTriangleModuleGenerators,A∪C∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic privateTriangleWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary privateTriangleWeights A) := by
  have stable : ∀ A∈J,∀ b∈privateTriangleModuleMoves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J privateTriangleModuleGenerators one A a
    rw [privateTriangle_generated]
    exact mem_image_of_mem _ bm
  rw [privateTriangle_board] at sub
  exact ⟨privateTriangleWeighted_law J sub stable,privateTriangleOrdinary_law J sub stable⟩

#print axioms privateTriangle_tied_board_law
end UnionClosedBoundary
