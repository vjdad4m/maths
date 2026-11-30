import CardinalityStableBoardTransport

namespace UnionClosedBoundary
open Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def privateRankFourPairModuleGenerators : Finset (Finset (Fin 6)) :=
  ({15,51} : Finset ℕ).image (decodeSubset 6)
def privateRankFourPairModuleGates : Finset (Fin 6) := decodeSubset 6 60
def privateRankFourPairWeights (i : Fin 6) : ℕ := if i.val=0 then 0 else if i.val=1 then 0 else if i.val=2 then 1 else if i.val=3 then 1 else if i.val=4 then 1 else 1
def privateRankFourPairModuleMoves : Finset ℕ := {0,15,51,63}
def privateRankFourPairModuleBoard : Finset ℕ := {0,4,8,12,15,16,20,24,28,31,32,36,40,44,47,48,51,52,55,56,59,60,63}

private theorem privateRankFourPair_generated :
    generatedFamily privateRankFourPairModuleGenerators=privateRankFourPairModuleMoves.image (decodeSubset 6) := by decide

private theorem privateRankFourPair_board :
    disjointFamilyProduct privateRankFourPairModuleGates.powerset (generatedFamily privateRankFourPairModuleGenerators)=
      privateRankFourPairModuleBoard.image (decodeSubset 6) := by decide

private theorem privateRankFourPair_bounds : ∀ a∈privateRankFourPairModuleBoard,a<2^6 := by decide

private def privateRankFourPairOrdinaryEdges : Finset (LocalCreditEdge ℕ) := {⟨0,63,4⟩,⟨4,55,2⟩,⟨8,59,2⟩,⟨16,31,2⟩,⟨32,47,2⟩}

private theorem privateRankFourPairOrdinary_law (J : Finset (Finset (Fin 6)))
    (sub : J⊆privateRankFourPairModuleBoard.image (decodeSubset 6))
    (stable : ∀ A∈J,∀ b∈privateRankFourPairModuleMoves,A∪decodeSubset 6 b∈J) :
    0≤∑ A∈J,maskWeightedOrdinary privateRankFourPairWeights A := by
  apply stable_board_sparse_budget 6 privateRankFourPairModuleBoard privateRankFourPairModuleMoves
    (maskWeightedOrdinary privateRankFourPairWeights) privateRankFourPair_bounds privateRankFourPairOrdinaryEdges
  · decide
  · decide
  · decide
  · decide
  · exact sub
  · exact stable

private def privateRankFourPairWeightedEdges : Finset (LocalCreditEdge ℕ) := {⟨0,63,4⟩,⟨4,55,5⟩,⟨8,59,5⟩,⟨12,63,2⟩,⟨15,63,2⟩,⟨16,31,5⟩,⟨20,31,2⟩,⟨24,31,2⟩,⟨32,47,5⟩,⟨36,47,2⟩,⟨40,47,2⟩,⟨48,63,2⟩,⟨51,63,2⟩}

private theorem privateRankFourPairWeighted_law (J : Finset (Finset (Fin 6)))
    (sub : J⊆privateRankFourPairModuleBoard.image (decodeSubset 6))
    (stable : ∀ A∈J,∀ b∈privateRankFourPairModuleMoves,A∪decodeSubset 6 b∈J) :
    0≤∑ A∈J,maskWeightedIntrinsic privateRankFourPairWeights A := by
  apply stable_board_sparse_budget 6 privateRankFourPairModuleBoard privateRankFourPairModuleMoves
    (maskWeightedIntrinsic privateRankFourPairWeights) privateRankFourPair_bounds privateRankFourPairWeightedEdges
  · decide
  · decide
  · decide
  · decide
  · exact sub
  · exact stable

theorem privateRankFourPair_tied_board_law (J : Finset (Finset (Fin 6)))
    (sub : J⊆disjointFamilyProduct privateRankFourPairModuleGates.powerset (generatedFamily privateRankFourPairModuleGenerators))
    (one : ∀ A∈J,∀ C∈privateRankFourPairModuleGenerators,A∪C∈J) :
    (0≤∑ A∈J,maskWeightedIntrinsic privateRankFourPairWeights A) ∧
    (0≤∑ A∈J,maskWeightedOrdinary privateRankFourPairWeights A) := by
  have stable : ∀ A∈J,∀ b∈privateRankFourPairModuleMoves,A∪decodeSubset 6 b∈J := by
    intro A a b bm
    apply stable_trace_generated J privateRankFourPairModuleGenerators one A a
    rw [privateRankFourPair_generated]
    exact mem_image_of_mem _ bm
  rw [privateRankFourPair_board] at sub
  exact ⟨privateRankFourPairWeighted_law J sub stable,privateRankFourPairOrdinary_law J sub stable⟩

#print axioms privateRankFourPair_tied_board_law
end UnionClosedBoundary
