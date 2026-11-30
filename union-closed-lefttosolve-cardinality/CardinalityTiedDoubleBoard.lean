import CardinalityStableBoardTransport

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def privateDoubleModuleGenerators : Finset (Finset (Fin 4)) :=
  ({13,14} : Finset ℕ).image (decodeSubset 4)
def privateDoubleModuleGates : Finset (Fin 4) := decodeSubset 4 3
def privateDoubleWeights (i : Fin 4) : ℕ := if i.val<2 then 1 else 0
def privateDoubleModuleMoves : Finset ℕ := {0,13,14,15}
def privateDoubleModuleBoard : Finset ℕ := {0,1,2,3,13,14,15}

private theorem privateDouble_generated :
    generatedFamily privateDoubleModuleGenerators=privateDoubleModuleMoves.image (decodeSubset 4) := by decide

private theorem privateDouble_board :
    disjointFamilyProduct privateDoubleModuleGates.powerset (generatedFamily privateDoubleModuleGenerators)=
      privateDoubleModuleBoard.image (decodeSubset 4) := by decide

private theorem privateDouble_bounds : ∀ a∈privateDoubleModuleBoard,a<2^4 := by decide

private def privateDoubleOrdinaryEdges : Finset (LocalCreditEdge ℕ) := {⟨0,15,2⟩}

private theorem privateDoubleOrdinary_law (J : Finset (Finset (Fin 4)))
    (sub : J⊆privateDoubleModuleBoard.image (decodeSubset 4))
    (stable : ∀ A∈J,∀ b∈privateDoubleModuleMoves,A∪decodeSubset 4 b∈J) :
    0≤∑ A∈J,maskWeightedOrdinary privateDoubleWeights A := by
  apply stable_board_sparse_budget 4 privateDoubleModuleBoard privateDoubleModuleMoves
    (maskWeightedOrdinary privateDoubleWeights) privateDouble_bounds privateDoubleOrdinaryEdges
  · decide
  · decide
  · decide
  · decide
  · exact sub
  · exact stable

private def privateDoubleWeightedEdges : Finset (LocalCreditEdge ℕ) := {⟨0,15,2⟩,⟨1,15,1⟩,⟨2,15,1⟩,⟨13,15,1⟩,⟨14,15,1⟩}

private theorem privateDoubleWeighted_law (J : Finset (Finset (Fin 4)))
    (sub : J⊆privateDoubleModuleBoard.image (decodeSubset 4))
    (stable : ∀ A∈J,∀ b∈privateDoubleModuleMoves,A∪decodeSubset 4 b∈J) :
    0≤∑ A∈J,maskWeightedIntrinsic privateDoubleWeights A := by
  apply stable_board_sparse_budget 4 privateDoubleModuleBoard privateDoubleModuleMoves
    (maskWeightedIntrinsic privateDoubleWeights) privateDouble_bounds privateDoubleWeightedEdges
  · decide
  · decide
  · decide
  · decide
  · exact sub
  · exact stable

theorem privateDouble_tied_board_law (J : Finset (Finset (Fin 4)))
    (sub : J⊆disjointFamilyProduct privateDoubleModuleGates.powerset (generatedFamily privateDoubleModuleGenerators))
    (one : ∀ A∈J,∀ C∈privateDoubleModuleGenerators,A∪C∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic privateDoubleWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary privateDoubleWeights A) := by
  have stable : ∀ A∈J,∀ b∈privateDoubleModuleMoves,A∪decodeSubset 4 b∈J := by
    intro A a b bm
    apply stable_trace_generated J privateDoubleModuleGenerators one A a
    rw [privateDouble_generated]
    exact mem_image_of_mem _ bm
  rw [privateDouble_board] at sub
  exact ⟨privateDoubleWeighted_law J sub stable,privateDoubleOrdinary_law J sub stable⟩

#print axioms privateDouble_tied_board_law
end UnionClosedBoundary
